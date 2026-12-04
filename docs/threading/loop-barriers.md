# Barriers inside loops

Why `splitScoped` cannot compile a tiled matrix multiply, what rewrite does, which side conditions
it needs, and why those conditions are weaker than the barrier invariants and resource contracts
the GPU-verification literature requires. The companion note is
`docs/threading/thread-model.md`, which this one extends at its § 5; code lives in
`Lang/Core/Scoped.lean`.

**The contract is a list of names, not a predicate.** GPUVerify asks the author what is *true* of
shared memory at a barrier; VerCors asks what *permissions* cross it. This design asks only which
thread-local values cross it. That is enough because the obligation being discharged is
disjointness of footprints, not agreement of values — and § 6 marks exactly where that stops being
true.

## 1. What is unreachable today

`splitScoped` walks a thread body as a flat list of statements and cuts at every `syncAt`. A loop
is one statement in that list, so a barrier inside it is invisible to the cut. Tiled matmul is the
canonical case, and it has two barriers per iteration, both load-bearing:

```text
for kt in 0 .. T:
    As[me] := A[row, kt*w + me]        phase L : fill the tile
    Bs[me] := B[kt*w + me, col]
    syncthreads                        (1) tile complete before anyone reads it
    acc += As[...] * Bs[...]           phase C : consume the tile
    syncthreads                        (2) reads complete before the tile is overwritten
```

Drop (1) and a thread reads a tile element its neighbour has not written. Drop (2) and a fast
thread begins iteration `kt+1`'s store over a cell a slow thread is still reading — a
write-after-read race that the first barrier does nothing about. Two barriers, two different
hazards.

Unrolling is a real escape and it works today: `Lang/Core/Roll.lean` turns a bounded `for` into
straight-line text, after which the body is `L, cut, C, cut, L, cut, C, …`, a flat list with `2T`
phases, which `splitScopedPar` already handles for any phase count. It costs code size linearly in
`T`, which `docs/evaluation/scale.md` measures. Fine at the 12×12 scale of `Examples/Scale`;
not a method.

## 2. The rewrite: turn the nesting inside out

```text
   par over threads [ for kt: L(kt) ; cut ; C(kt) ; cut ]
                              │
                              ▼
   for kt: ( par over threads [L(kt)] ; par over threads [C(kt)] )
```

The loop moves outside the fork and each iteration forks once per phase. This is the loop form of
the same idea as `splitScoped`: the barrier is replaced by *sequential order between two forks*,
which is what a barrier means. The difference is only that the order now sits under a loop, so the
theorem is by induction on the trip count rather than by a single application.

## 3. Three side conditions

**(a) The trip count does not depend on data.** If one thread runs the loop five times and another
six, the sixth barrier is reached by one thread alone and the kernel hangs. GPUVerify spends real
machinery on this because it analyses divergent SPMD text; here a kernel is a function of the
index, so a bound that is not thread-dependent is visible in the source and the check is syntactic.
-- ref: Betts et al., *GPUVerify*, OOPSLA 2012 / TOPLAS 37(3) 2015

**(b) For every `kt`, the two phases are internally race-free.** The existing `wfB` obligation,
now parameterised by the tile number. § 7 is how it is discharged without unrolling the code.

**(c) Everything thread-local that survives a cut is declared.** A fork restores the pre-fork
register file (`Lang/Core/Prog.lean:118`), so a value written before a barrier and read after it is
gone. `cutOK` (`Lang/Core/Analysis.lean:179`) already computes liveness at a cut; the loop adds the
back edge as one more cut.

Condition (c) is the loop invariant, and **it is a liveness invariant, not a data invariant.** It
says "at the top of each iteration, every live value is one of these names" — not "shared memory
holds tile `kt` of `A`". Nothing relates the heap at iteration `kt` to the heap at `kt+1`, so the
induction over `T` carries no relation between states. That absence is the whole reason this design
needs less annotation than the literature, and § 5 is the price paid for it.

## 4. Where the rewrite does not hold

The first version of this design discharged (c) by forbidding carried state outright, which would
have forced an accumulator into memory. That is affordable for matmul and ruinous elsewhere.

| kernel | survives | why |
| --- | --- | --- |
| tiled matmul, conv, stencil | yes | one carried accumulator |
| block reduction, `if (tid < s)` | yes | the active-thread branch is indexed, not data-dependent |
| flash attention | only with § 5 | carries running max, running sum and the output tile, in registers, by design |
| softmax / layernorm, two pass | only with § 5 | carries the max between passes |
| double-buffered tiles | no | phases deliberately overlap: iteration `kt+1`'s load runs during `kt`'s compute |
| warp-synchronous, no `__syncwarp` | no | relies on lockstep that is not in the semantics, and is unsound on hardware after Volta |
| Hopper `mbarrier`, async copy | no | phases become a dataflow graph, not a list |

Flash attention is the case that falsified the first version. It carries three per-thread values
across every barrier, and spilling them to shared memory is not a restructuring of the kernel, it
is a different kernel.
-- ref: Dao, Fu, Ermon, Rudra & Ré, *FlashAttention*, NeurIPS 2022; Dao, *FlashAttention-2*, 2023

Double buffering stays out, and this is a decision rather than a gap: the overlap is the
optimisation, so a rewrite that separates the phases is not compiling that program but replacing
it. Admitting it by weakening a condition would produce a theorem about a kernel nobody wrote.

## 5. The repair: phases return values

Rather than forbid carried state, declare it and let the fork hand it back.

```text
par over threads [ … ] carrying (acc, m, l)
```

Each thread's phase returns its carried values; the loop threads the vector of them into the next
phase. The barrier stops being a wall that erases thread-local state and becomes a point at which
that state is explicitly handed over.

**What the carry compiles to is a per-thread memory cell, and that is enough.** This was the open
question when the design was written, and `Test/LoopBarriers.lean` settles it: both acceptance
cases pass with the carried values placed in private cells, one per thread, written at the end of
each phase and read at the start of the next. Separation is free, because after the launch is
written out each thread's cell is a distinct literal address, so the existing footprint check
decides it.

`par` is also already N-ary and already carries a continuation `Results αs → ParM β` over a
type-indexed spine of children (`Paralever/Core/ParM.lean`, and `CLAUDE.md` fact 5), so a carry
could instead be threaded as a fork result and kept in registers. That route is now an
**optimisation** — it removes the per-phase load and store — and not a prerequisite. The first
version of this note had it the other way round.

Condition (c) then softens from *nothing is live at a cut* to *everything live at a cut is
declared*, which is checkable in the same pass that computes `cutOK`: live-out at the cut must be
a subset of the declared list, and a missing name is named in the diagnostic. A contract that is
too small is rejected; one that is too large is harmless.

## 6. Why this needs less than the literature

The GPU-verification line of work reasons about **values**; this project reasons about **which
cells are touched**. That is why the annotation burden differs, and it is also the boundary where
the advantage disappears.

| approach | what the author writes at a barrier | what it buys |
| --- | --- | --- |
| GPUVerify, adversarial abstraction | nothing | shared memory becomes unknown at each barrier; data-dependent kernels unverifiable |
| Barrier invariants | a predicate over shared state | precision recovered; prefix sum and stream compaction verified |
| VerCors, permission-based | a redistribution of read/write permissions | modular, compositional barrier contracts |
| this design | the names of the thread-local values crossing | the loop needs no data invariant at all |

-- ref: Chong, Donaldson, Kelly, Ketema & Qadeer, *Barrier Invariants: A Shared State Abstraction
   for the Analysis of Data-Dependent GPU Kernels*, OOPSLA 2013, DOI 10.1145/2509136.2509517
-- ref: Blom, Huisman & Mihelčić, *Specification and verification of GPGPU programs*,
   Sci. Comput. Program. 95(3):376–388, 2014; Amighi, Darabi, Blom & Huisman, SEFM 2015, for the
   atomic extension with group- and kernel-level resource invariants
-- ref: Li & Gopalakrishnan, *Scalable SMT-based verification of GPU kernel functions* (PUG),
   FSE 2010, for the earlier barrier-interval formulation

Wiping shared memory at a barrier costs a value-based analysis everything and costs this one
nothing, because a footprint is computed from indices. In tiled matmul every index is affine in the
tile number and the thread id — `A[row, kt*w + me]` — so disjointness is decidable with no
knowledge of any value in shared memory.

**That advantage ends exactly when an index is read from memory.** A scatter, a sparse or blocked
attention whose block indices come from a lookup table, a sort by computed key: there the footprint
is data-dependent, our check has nothing to say, and barrier invariants are the right tool. The
honest claim is narrower than "less annotation than GPUVerify" — it is *less annotation on kernels
whose addressing is affine*, which is most dense linear algebra and no sparse kernel.

## 7. Discharging the per-tile obligation

Condition (b) is a `∀ kt < T` statement, and `T` is a literal in every kernel of interest. So:
**check unrolled, emit rolled.** Decide `wfB` for each `kt` separately at check time while the
emitted program keeps its loop. The cost is linear in `T` at check time and constant in code size,
which is the opposite trade from § 1's unrolling escape. The loop theorem is then plain induction
on `T`, each step reusing the per-phase result.

When `T` is not a literal, `Lang/Smt/Vc.lean` already substitutes registers away and builds a
symbolic footprint query; a `∀ kt` is one more quantifier. That route reports *discharged by* a
solver and never *proved*, per `docs/proving/smt-vc.md`, so it is the fallback and not the default.

## 8. Padding, and what the theorem does not say

Declaring a shared tile with a padded stride to avoid bank conflicts — `As[32][33]`, addressed
`i*33 + j` — does not disturb any of this. The address stays affine, so condition (b) is decided
exactly as before, and padding can only separate accesses further: a kernel that passed unpadded
passes padded. Declare the buffer at its padded shape and `Arena` reserves the cells.

Two consequences are worth stating rather than leaving to be discovered.

Reading a padding cell nobody wrote is **not** caught. The theorem says the parallel and sequential
readings agree; an uninitialised read gives the same default on both sides, so the theorem holds
and the program is still wrong. This is a limit on what `ParSeqEq` means, not a hole in its proof.

Reading past the padding into the neighbouring buffer **is** caught, by the allocator's
`live_disjoint`. If that access was deliberate, the fix is to declare one larger buffer, not to
weaken the check.

## 9. Runnability

A rewrite that only produced a verifiable program would be useless, so it matters which artefact
actually executes. Three levels, and the barrier survives at only one of them:

```text
   spec   :  for kt: par[L(kt)] ; par[C(kt)]           what the theorem is about
   check  :  per phase, per tile: footprints disjoint   decided here
   run    :  real threads
```

Today the runnable artefact is the spec itself. `ParProg.runTask` (`Lang/Core/Exec.lean:23`) spawns
a `Task` per `par` child, and `runTask_eq_runTaskSeq` says the threaded run agrees with the
sequential one whenever `wfB` accepts — so the split program runs on real threads with its proof
attached. The cost is a join and a re-fork at every phase boundary, which is exactly the cost
`__syncthreads()` exists to avoid. That is honest but it is not a GPU.

Running the *rolled, barriered* program instead needs a barrier in the execution target, which
`ParM` does not have. Per `CLAUDE.md` fact 1, nothing is ever proved about the `Task` target:
`(Task.spawn f).get = f ()` holds by `rfl`, so a theorem stated there is vacuous. A real barrier
would therefore be validated the way the rest of the compilation target is — differentially,
against the split program, on the corpus the harness already runs twice and compares
(`Bench/Threads.lean`). The split stays the specification; the barrier implementation is an
optimisation measured against it, never a second definition.

This also settles the counterexample recorded at `docs/threading/thread-model.md` § 5. "Erase the
barrier and read thread at a time" was never the intended sequential reading; the phase-ordered one
is. The gated difference there (`0` against `2`) is a statement about barrier *erasure* — a thing
to refuse, not a thing to want — and the phase-ordered spec is what both the proof and the run use.

## 10. Where this stands

**The loop was never the blocker.** A bounded `for` is written out by the front end before any of
this is reached, so a tile loop with barriers arrives at `splitScoped` as a flat statement list
with `2T` phases, which it already handles for any phase count. What actually refused tiled matmul
was condition (c), the carried accumulator. § 5 is therefore the load-bearing part of this note and
§ 2 is the part that can wait.

Shipped, with every gate green:

- `Test/LoopBarriers.lean` — tiled matmul (`C = A·B`, two blocks, two tiles, three barriers) and
  the attention shape (three carried values, a rescale reading both the old and the new maximum, a
  tile every thread reads but one thread wrote). Each is refused as one fork, accepted after the
  split, and checked against the algorithm written as an ordinary Lean fold rather than against
  numbers put down by hand. Each also gates the **negative** fact that erasing the barrier gives a
  different answer — for matmul every entry of the product is wrong — which is the anti-vacuity
  witness for the barrier itself.
- `Lang/Core/Launch.lean` — `syncGrid` / `syncBlock` / `syncWarp` for the scope depths,
  `coordOf` with `inBox_coordOf` and `coordOf_linBox` proving it inverts `linBox`, and
  `launchScoped ns k kernel`, which takes the index space **at the call site** so a kernel does not
  name its own grid. `launchOK` is the `Bool` gate; `launchScoped_parSeqEq` is the equivalence,
  with `wfB` on the compiled form as its only hypothesis.
- `Test/Launch.lean` — one kernel body launched at `[2,2]`, `[1,4]` and `[2,4]` with no edit.

Still to build, in order:

1. The carry contract in the surface language, so the author writes the names and the compiler
   places the cells. Today both acceptance cases place them by hand.
2. The loop–fork interchange of § 2, which keeps the emitted code rolled. This is a code-size
   optimisation now, not a correctness gap, and § 7 is how its obligation is discharged.
3. Carries kept in registers via `par`'s results, removing the per-phase load and store.
4. `syncAt` as a real barrier in the execution target, validated differentially per § 9.

The acceptance case is flash attention, not tiled matmul. Matmul is what the first version of this
design already handled; attention is the one that found its hole, and it is the one to extend
first when any of the above changes.
