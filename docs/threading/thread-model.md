# The thread model

Why `ParProg.synchronize` cannot express `__syncthreads()`, what interface a scoped barrier needs,
and how that interface is a grouping on an index space rather than a new semantics. Code:
`Paralever/Threads/`. The partner note on memory is `docs/extending/memory-model.md`; the one on
operations is `docs/extending/atomics.md`.

**Thread aliasing is safe; memory aliasing is not.** Memory needs `addr : Loc → Addr` because two
virtual names landing on one cell breaks the frame law — `Paralever/Memory/Alias.lean`'s
`mirrored_write_visible` is the witness. The thread analogue has no such witness: two virtual
threads landing on one core are *sequentialized*, which refines a schedule, and `ParSeqEq` already
quantifies over every schedule through `Reaches`. A virtual/physical split for threads would be
symmetric with memory's and empty. There is none.

## 1. What the repository could not say

A reviewer asked where a write becomes visible to another thread, and how a tiled kernel proceeds.
`docs/extending/memory-model.md` §§ 5–6 answers the visibility half: sequential consistency by
interleaving, DRF-SC as an interface assumption, caches as a cost axis. What had no answer is the
structural half — **a barrier that synchronizes some threads and not others.**

`ParProg.synchronize` is not that barrier. It is a no-op in both interpreters
(`Lang/Core/Prog.lean:124,151`), has an empty footprint (`:206`), is accepted unconditionally by
`wfB` (`:286`), and is *refused inside a `parallel` thread* (`Lang/Compile/Lower.lean:681-686`,
`Diag.p106`). It is a host-side join, as `docs/proving/autopar.md` says, and a host-side join is
what `__syncthreads()` is not.

The consequence is a whole class of kernel. Write a per-block scratch buffer, `__syncthreads()`,
read what your block-mates wrote: that program is not Bernstein-independent read as one fork, and
the repository has no way to say it is independent *within each barrier interval*, which is the
reason it is correct.

## 2. The interface

Three things vary across CUDA, Pallas and Triton: the shape of the index space, which threads share
which memory, and which threads a barrier stops. All three are one structure — a hierarchy of
groupings on the index space — so the interface is one relation with laws, mirroring `MemModel`
field for field.

```text
Tid   := List Nat        a coordinate, outermost level first
Scope := Nat             a level of the hierarchy; 0 is the whole space, dims.length is one thread

class ThreadModel where
  dims    : List Nat                      the index space
  Shares  : Scope → Tid → Tid → Prop      "one group at this scope"
  sharesB : Scope → Tid → Tid → Bool      + sharesB_iff
  shares_refl / shares_symm / shares_trans
  shares_mono : k' ≤ k → Shares k p q → Shares k' p q
  shares_bot  : InBox dims p → InBox dims q → Shares dims.length p q → p = q
```

`Shares` is a parameter rather than prefix equality for the reason `MemSep` is a parameter rather
than `≠`: a warp is a group no prefix names, and a deliberately imprecise model is a group coarser
than the hardware's. An instance may be ignorant; it may not lie.

The laws, restated as a standalone `Prop` in `ThreadSound` so the headline theorem can name them,
are five and separately attributable.

| conjunct | what it says | attribution |
| --- | --- | --- |
| 1–3 | `Shares k` is an equivalence, so a scope's groups are its classes | Köpcke, Gorlatch & Steuwer, *Descend*, PLDI 2024, DOI 10.1145/3656411 — a kernel is scheduled over a hierarchy of execution resources |
| 4 | a finer group sits inside a coarser one | Hower et al., *Heterogeneous-Race-Free Memory Models*, ASPLOS 2014, pp. 427–440; Hower & Howes, *HRF-Relaxed*, TACO 12(1) 2015 — paired synchronization at two scopes is race-free under scope inclusion |
| 5 | the bottom scope's groups are singletons | *CUDA au Coq*, the register → thread → warp → block layering |

`Test/Threads.lean` shows each of the five is independent of the other four: a grouping on `[2,2]`
satisfying the rest and failing that one. The two coordinates `[5,5]` and `[6,6]` sit outside the
box, which is what lets a grouping relate them without disturbing `shares_bot`.

## 3. Instances

| instance | `Shares k p q` | what it is for |
| --- | --- | --- |
| `boxed ns` | `p.take k = q.take k` | the prefix model; CUDA, Pallas and Triton all fit it |
| `unthreaded` | `boxed []` | the registered default: one scope, one thread, nothing grouped |
| `cuda g b` | `boxed (g ++ b)` plus names | `blockScope g`, `gridScope`, `blockIdx`, `threadIdx` |
| `coarse ns` | `True` above the bottom, `=` at and past it | the deliberately imprecise model |

`coarse` is the precision counterexample, as `paged` is for memory: sound, and wrong about the
hardware. `Test/Threads.lean` gates one pair the two models answer differently, so a theorem that
depended on which model is registered would not survive.

**Why `coarse`'s cut is `<` and not `=`.** The obvious reading — everything shares except at
`dims.length` — fails `shares_mono`, because a scope *past* the bottom would then group everything
while the bottom separated. The groups must be singletons at and past `dims.length`.

**A warp is not a missing grouping.** It is the lane level written as two levels: a block of `n`
lanes with warp width `w` is the block shape `[n / w, w]`, and `__syncwarp()` is the scope between
block and thread. `Threads/Cuda.lean`'s `warpedBlock` is that abbreviation, and nothing about the
class changes to accommodate it.

### What the index space reaches

| need | what covers it |
| --- | --- |
| `blockIdx.{x,y,z}` / `threadIdx.{x,y,z}` | `dims = [gz,gy,gx,bz,by,bx]`; the coordinate has length 6 |
| `__syncthreads()` | `blockScope g` — the grid prefix |
| `grid.sync()` | `gridScope`, the join-and-refork case |
| `__syncwarp()` | `warpedBlock n w` |
| Pallas / Triton grid, `program_id(axis=i)` | `dims` is the grid shape; `program_id i` is `p.getD i 0` |
| Pallas's lexicographic traversal | `LoopNest.parDepth` (`Lang/Core/Loop.lean:50-63`) already splits forked from sequential levels |
| `globalTid` | `linBox dims p`, injective on the box (`Theory/Box.lean:157`) |
| per-block `__shared__` | replica addressing; separation from `base_linBox_ne_of_ne` (`Box.lean:199`) |

**Not covered, deliberately:** warp divergence and `__shfl`; dynamic parallelism, streams and
multi-GPU; and anything below the Pallas level on a TPU, where the systolic array is hardware and
the formal work is RTL verification rather than program semantics.

## 4. In what sense the choice does not matter

`par_seq_eq` has one hypothesis, `wfB s = true`, and the thread model does not add to it. What a
thread model changes is which programs `wfB` can accept: a kernel refused as one fork is accepted
once its barrier intervals are separate forks. The theorem is the same theorem.

So the registered instance is `unthreaded`, and `Threads/Default.lean` says why: the empty index
space groups nothing, so every verdict the repository produced before the thread model exists
produces the same verdict after it. That is checked, not asserted — the 21-file corpus sweep in
§ 6 below is run after every stage and must diff empty.

`ThreadModel.Prefixed` is the precision class: a model whose groups are exactly coordinate
prefixes, which is what an instance addressing a per-scope buffer by `linBox (dims.take k)` needs,
since it names a group by a prefix. `boxed` and `cuda` satisfy it; `coarse` does not, and
`Test/Threads.lean` proves that it does not.

## 5. The scoped barrier is nested forks, not a primitive

```text
par over box ns  ( A p ; syncAt k ; B p )

  ==>  par over box (ns.take k)              the groups, still parallel with each other
         ( par over box (ns.drop k)  A (g ++ t)      phase 1 of this group
         ; par over box (ns.drop k)  B (g ++ t) )    phase 2, after phase 1
```

`syncAt 0` degenerates to `par A ; par B`, the whole-fork join-and-refork. `syncAt k` for `k > 0`
keeps the groups parallel with each other, which is exactly what makes `__syncthreads()` different
from a join.

Nested `.par` is already fully supported: `wfB`'s `.par` case recurses through `wfAllB`
(`Prog.lean:280`), `WellFormed` has the same shape (`Core/Access.lean:236-248`), and
`Examples/Programs/MergeSort.lean:664` discharges a whole recursive fork tree with one `decide`. So
the decomposition needs no change to `Core/`, to `ParM`, or to `par_seq_eq`.

`Lang/Core/Scoped.lean` is that compilation. A scope-`k` group is a run of `groupSize ns k`
consecutive threads, because `boxed`'s groups are coordinate prefixes and `linBox` is row-major —
`Threads/Boxed.lean`'s `shares_iff_chunk` proves it. So the grouping is a *slice* of the thread
list: no search, no per-pair test.

Two side conditions, both already computable here:

1. **Register liveness.** A fork restores the pre-fork register file
   (`Lang/Core/Prog.lean:118`), so a register written before the barrier and read after it would go
   stale. `cutOK` (`Lang/Core/Analysis.lean:179`) is the condition, and
   `AutoPar/Rewrite.lean:34-39` already records that its own barrier-free gate "needs a liveness
   condition this route does not yet state". Connecting the two is the remaining work.
2. **Barrier uniformity.** No barrier under a data-dependent `ifElse` or `loop`. Because a kernel
   here is a Lean function of the index, a barrier in straight-line position is automatically at
   the same point in every thread: **barrier divergence is structurally impossible for the uniform
   case.** GPUVerify needs generation-id barrier semantics because it works on divergent SPMD text;
   the functional-kernel representation makes the common case free.
   -- ref: Betts, Chong, Donaldson, Qadeer & Thomson, *GPUVerify*, OOPSLA 2012 / TOPLAS 37(3) 2015

### What is proved, and what is not

`splitScopedPar_syncAtFree` — the compiled fork carries no `syncAt`. This is the one that matters,
because both interpreters *erase* `syncAt`: a barrier that survived the split would not be an
error, it would silently mean the barrier-free program. Proving the barrier is gone is what
separates compiling it from ignoring it.

`splitScoped_parSeqEq` — `wfB (splitScoped ns k s) = true` gives `ParSeqEq`, by `par_seq_eq` and
nothing else. The split adds no hypothesis to the metatheorem. What it buys is that `wfB` can
*accept* the program: one fork carrying a barrier is checked across the barrier and refused.

**There is deliberately no theorem that the split preserves the unsplit program's heap.** It would
be false. Since `syncAt` is erased, the unsplit sequential reading is thread at a time —
`A₀;B₀;A₁;B₁;…` — while the split reads `A₀;A₁;…;B₀;B₁;…`. For the tiled kernel in
`Test/Threads.lean` the two differ at the first output cell, `0` against `2`, and both values are
gated there. The split does not preserve a meaning; it *supplies* one, which is what a barrier with
no node in `ParM` requires. The earlier plan for this file sketched a `splitScoped_heap` saying
otherwise; that sketch was wrong, and the gated counterexample is why.
`docs/threading/loop-barriers.md` § 9 places this: the phase-ordered reading is the specification,
and the counterexample is about barrier *erasure*, which is a thing to refuse rather than to want.

A barrier inside a loop is out of reach of `splitScoped` entirely, because `syncPhases` cuts a flat
statement list and a loop is one statement in it. That is the subject of
`docs/threading/loop-barriers.md`, which is where tiled matmul and attention are handled.

## 6. The conservativity check

Run after every stage; a single differing line means the thread model changed behaviour on a
program that has no threads in it.

```bash
lake build paralever
for f in Examples/Language/*.prl Examples/Scale/matmul12.prl; do
  echo "=== $f"; ./.lake/build/bin/paralever check "$f"
done > verdicts-after.txt
diff verdicts-before.txt verdicts-after.txt     # must be empty
```

21 files. Build with `lake build` first and invoke the binary directly — `lake exe paralever` mixes
build chatter into the output. The existing suites are the real gate: `Test/Sanity.lean`,
`Test/AccessSanity.lean`, `Test/Lang.lean`, `Test/Tool.lean`, `Test/Heaps.lean` and `Test/Box.lean`
must pass **unedited**, because an edit needed there means the abstraction leaked.

## 7. Where this stands

Shipped: the interface and its five laws, the four instances, `shares_iff_chunk`, the `syncAt`
constructor on `ParProg`, `splitScoped` with its gate and its two theorems, and `Test/Threads.lean`
— including the tiled kernel refused as one fork and accepted after the split, and its negative
twin reading another group's scratch, which stays refused.

Not yet shipped: the `space : Space` field on `Buf` that would give a buffer a per-group replica,
so a `__shared__` array is separated by `base_linBox_ne_of_ne` rather than by hand-chosen
addresses; `SpaceSound`, the bridge saying that threads which do not share a scope do not share
that scope's memory; and the `.prl` surface keyword for `syncAt`, which reserves a token and is a
decision of its own.

Two smaller things the implementation settled that the design did not anticipate. `phases` splits
on a *bare* `synchronize` only — `isPhaseCut`, not `isSynchronize` — because `joinPhases` puts the
separator back and has no scope to put back; `joinPhases_phases` is gated in `Test/Lang.lean` and
had to stay exact. And `splitScoped` takes the index space `ns` as an argument rather than reading
it off a registered `ThreadModel`, because a `ParProg` fork is a list of thread bodies and carries
no coordinate: the caller is the only one who knows which position is which thread.
