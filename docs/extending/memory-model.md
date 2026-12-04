# The memory model, abstracted

Why `State` is a flat total array today, what interface the theorem actually consumes, and how to
make the memory model a parameter so that stacks, blocks, pages and address translation are
instances rather than rewrites. Nothing here is implemented yet.

This is the **first** of the two planned generalizations. The second, independence becoming
commutativity so that atomics are admissible, is `docs/extending/atomics.md`, and it should be done after this
one: this refactor is confined to four files and has a trivial conservativity check, so proving it
first means nothing already proved can quietly weaken underneath the harder work.

Companion reading: `docs/theory/semantics.md` (the heap and `step`), `docs/theory/access.md` (footprints),
`docs/language/layout.md` (buffers and placement), `docs/proving/smt-vc.md` (the residual obligation).

## 1. What the theorem actually consumes

The heap is a total map (`Core/Semantics.lean:17`), and three lemmas about it carry everything:

```lean
State.update_same  :           (σ.update l v) l = v
State.update_other : k ≠ l →   (σ.update l v) k = σ k
State.update_comm  : l₁ ≠ l₂ → (σ.update l₁ v₁).update l₂ v₂ = (σ.update l₂ v₂).update l₁ v₁
```

`update_comm` already carries the comment that it is "the whole sequentialization theorem in
miniature: everything else is bookkeeping that lifts this one fact to whole programs." That comment
is the design: if those three facts hold, the theorem holds. The concrete `Loc → Val` is incidental.

## 2. The interface

Replace the fixed heap by a parameter, with the inequality in the two frame laws replaced by a
relation that must be supplied and justified.

```text
MemSep : L → L → Prop                              -- "these two names cannot be the same cell"

get_set_same  :                  get (set σ l v) l = v
get_set_other : MemSep l k  →    get (set σ l v) k = get σ k
set_set_comm  : MemSep l k  →    set (set σ l v) k w = set (set σ k w) l v
MemSep_symm   : MemSep l k  →    MemSep k l
```

Today's model is the instance `L := Nat`, `MemSep l k := l ≠ k`, and the four obligations are
`update_same`, `update_other`, `update_comm` and `Ne.symm`, all of which already exist.

**`MemSep` is primitive, not derived from `≠`, and that is the whole point.** Under aliasing two
distinct names denote one cell, so `l ≠ k` holds while the frame law fails and the theorem becomes
false. Making separation a parameter with proof obligations means an unsound alias analysis cannot
be installed: the laws do not typecheck. Soundness by construction rather than by review.

## 3. Instances

| model | `L` | `MemSep l k` |
| --- | --- | --- |
| flat array (today) | `Nat` | `l ≠ k` |
| blocks — stack frames, globals, pages, allocations | `Block × Offset` | `b ≠ b' ∨ i ≠ j` |
| sized or typed access | `Block × Offset × Size` | the ranges do not overlap |
| virtual → physical | `Virt` | `trans l ≠ trans k` |
| objects, two names one object | `Loc` with `obj : Loc → Object` | `obj l ≠ obj k` |

The block row is the one to build on, and it is not speculative: it is CompCert's memory model.
Memory is a set of blocks whose sizes are fixed at allocation, an address is a block identifier plus
an offset, pointer arithmetic works inside a block and not across one, and isolation between blocks
comes from each block carrying a unique identifier. Stack frames, globals and heap allocations are
all blocks, so the stack/heap/page generality arrives as one instance rather than four. Version 2 of
the model adds per-cell permissions, which is the same shape again.
-- ref: Leroy, Appel, Blazy & Stewart, *The CompCert Memory Model*, in *Program Logics for Certified
Compilers*, CUP 2014; Leroy & Blazy, JAR 2008; the nominal reformulation, which makes block identity
the explicit source of isolation

The last row answers "two locations target one object" without inventing a layer: an object **is** a
block. Name the block and let `MemSep` be block inequality.

The precedent for parameterising the state this way is Calcagno, O'Hearn & Yang, *Local Action and
Abstract Separation Logic* (LICS 2007), which abstracts from the concrete heap to separation algebras
and proves soundness over arbitrary ones. Take the *move* and not the algebra: a separation algebra
is a partial commutative monoid that splits the heap into disjoint domains, and `CLAUDE.md` records
the standing decision against that, because Bernstein permits two threads to read one cell and `∗`
does not. We want the abstraction without the splitting.

## 4. In what sense the choice does not matter

Precisely this sense, and no wider:

> **The theorem is instance-independent.** Every instance satisfying the four laws gets
> `par_seq_eq` with an identical statement and no new proof. A program certified under one memory
> model does not need re-certifying under another.

Two things that *do* change with the instance, and that should be stated rather than folded into the
word "performance":

**Precision.** A coarser `MemSep` relates fewer pairs, so fewer programs pass the check. Block-level
separation refuses two threads writing different offsets of one block; cell-level separation accepts
them. The theorem is equally true under both; the *verdict* differs. This is the usual completeness
axis of a static analysis, and it is a real difference in what the tool can certify.

**Cost.** `MemSep` sits inside `wfB`, which runs in the kernel via `decide`. A relation deciding
range overlap over structured addresses costs more per pair than `Nat` inequality, and the pair count
is quadratic in thread count. Expect the arena-sized corpus to feel it.

So the honest headline is: *pick the model that matches your hardware and your program; the theorem
follows you, the precision and the cost do not.*

**As an option.** Once the laws are a class, a model is selected per program rather than compiled in:
a `--memory flat|block|paged` flag on the command line, defaulting to `flat` so that every existing
`.prl` file behaves exactly as it does now. `check`'s verdict line should name the model it used,
since a verdict is only meaningful relative to one.

## 5. What this does **not** cover: coherence and consistency

Caches, store buffers and coherence protocols are **not** instances of this interface. They add no
names. They change *when* a write becomes visible to another thread. That is a different axis, and
putting it here would be the same category error as treating address translation as a memory
consistency model.

There are three independent axes, and keeping them apart is what makes each tractable:

```text
                  where an action acts        MemSep          (this document)
                  how two actions interact    Commutes        (docs/extending/atomics.md)
                  when a write becomes seen   consistency     (§6 below)
```

`MemSep` lives in `State`. `Commutes` lives in the hypothesis of the theorem. Consistency lives in
`step` and `Reaches`, and changing it is the most invasive of the three by a wide margin.

## 6. Where we stand on consistency, and when it becomes forced

**What the current semantics is.** `step` interleaves single actions over one shared total state, so
every execution is an interleaving of the per-thread program orders. That is sequential consistency,
exactly. There is no reordering, no buffering, no per-thread view.

**What a race does.** It goes to an absorbing `Conf.wrong`. That is catch-fire semantics, and it is
the same choice C++11 makes: a data race is undefined behaviour, so the model owes a racy program
nothing. -- ref: Reynolds, FSTTCS 2004 (grainless); Boehm & Adve, *Foundations of the C++ Concurrency
Memory Model*, PLDI 2008

**Why SC is not a cheat for the programs we certify.** Adve & Hill recast weak ordering as a contract
between software and hardware: software avoids data races, and hardware in exchange appears
sequentially consistent. Their DRF0 model delivers sequential consistency to programs with no data
race in any sequentially consistent execution. Our theorem's hypothesis *is* race-freedom, so the
programs in its domain are precisely the ones the contract covers, and SC is the right semantics for
them on any DRF-compliant machine. -- ref: Adve & Hill, *Weak Ordering — A New Definition*, ISCA
1990, pp. 2–14; Adve's thesis and the DRF1 follow-up

So the gap is **an assumption at the interface, not an unsoundness inside the theorem**: we assume
the compiler and the hardware honour DRF-SC. That belongs in Limitations, stated plainly.

**Two reasons the assumption is weaker on a GPU than on x86.** First, PTX is weakly ordered with
scoped synchronization and, unlike HRF and HSA, does **not** declare racy programs illegal, so the
catch-fire step is ours and not the vendor's. Second, measured GPU behaviour is worse than folklore:
thousands of litmus tests under stress produced weak behaviours resembling IBM Power, several
assumptions from academic work and vendor-endorsed guides turned out false, and NVIDIA issued an
erratum to the *CUDA by Example* spin-lock, which needed `__threadfence()`. The authors' model is a
variant of SPARC RMO structured around the scope hierarchy. -- ref: Lustig, Sahasrabuddhe & Giroux,
ASPLOS 2019; Alglave, Batty, Donaldson, Gopalakrishnan, Ketema, Poetzl, Sorensen & Wickerson, *GPU
Concurrency: Weak Behaviours and Programming Assumptions*, ASPLOS 2015

**When the consistency axis becomes mandatory.** Not at `MemSep`, and not at SC atomics. It becomes
forced the moment atomics weaker than sequentially consistent are admitted, because a relaxed atomic
is race-free *by definition* and yet not sequentially consistent, so DRF-SC stops covering it for
free. Concretely: `docs/extending/atomics.md` step 3, restricted to SC atomics, stays inside the contract;
acquire/release and relaxed orderings do not.

**If it is ever taken on.** The two established routes are axiomatic — execution graphs over
program order, reads-from, coherence and from-read, with acyclicity axioms, in the style of the
*herding cats* framework — and operational, with explicit per-thread buffers as in x86-TSO. The
axiomatic route is the one the GPU literature uses and the one a Lean development would find easier,
since the axioms are ordinary predicates over a candidate execution rather than a new step relation.
Note that a Lean 4 + Mathlib formalisation of PTX along exactly these lines already exists
(arXiv:2611.04447), so the sensible move is to *consume* it rather than rebuild it.
-- ref: Alglave, Maranget & Tautschnig, *Herding Cats*, TOPLAS 2014; Sewell, Sarkar, Owens, Nardelli
& Myreen, *x86-TSO*, CACM 2010; Lahav, Vafeiadis, Kang, Hur & Dreyer, *Repairing Sequential
Consistency in C/C++11*, PLDI 2017

**Recommendation.** Do not model weak memory. State DRF-SC as an interface assumption, keep atomics
sequentially consistent when they arrive, and record the GPU caveat above. The project's value is an
equality on the race-free fragment; the race-free fragment is exactly where the contract holds.

## 7. Pointers and aliasing

**Static aliasing** — two names for one cell, fixed at compile time. `MemSep` is a decidable static
relation, `wfB` decides it, nothing else changes.

**Dynamic aliasing** — `*p`, or `A[idx[i]]`, where the address depends on the heap. `MemSep` cannot
be static, and there are two routes.

*(a)* Index it by the state, `MemSep : S → L → L → Prop`, with a **stability** obligation: the writes
under consideration must not change `MemSep`. Fully general and honest, but it makes independence a
semantic rather than a syntactic condition, so `decide` stops working.

*(b)* Over-approximate the footprint statically and hand the residual to a solver. **This is already
built.** `Lang/Smt/Vc.lean` substitutes registers away and emits exactly "these symbolic addresses
are distinct", one query per fork, and `loadAt`/`storeAt` in `Lang/Core/Prog.lean` are why
`branch.prl` and `scatter.prl` return `Inconclusive`. The `vc` route *is* an aliasing escape hatch;
it has simply never been named as one.

Take (b) as the default and add (a) only when a program forces it.

## 8. The size of the refactor

`Disjoint` is already pointwise, which is what makes this cheap:

```lean
def Disjoint (a b : List Loc) : Prop := ∀ l, l ∈ a → l ∈ b → False   -- Core/Access.lean:47
```

Generalizing is one definition — `∀ l ∈ a, ∀ k ∈ b, MemSep l k` — which collapses to the present
`Disjoint` when `MemSep` is `≠`. Across `Core/` and `Theory/` that is **87 `Disjoint` sites and 5
`update_*` sites, in four files**: `Core/Semantics.lean`, `Core/Access.lean`, `Theory/Nest.lean`,
`Theory/WellFormedCanonical.lean`. Most of the 87 go through existing lemmas rather than unfolding,
so the work concentrates in `Access.lean` and in the `step_combined`/`WellFormed_preserved` pair.

## 9. The conservativity check

Instantiate `L := Nat`, `MemSep := (· ≠ ·)`. Every existing theorem must come back with its statement
unchanged, every example must keep its proof, and `wfB`'s verdict on every corpus file must be
byte-identical. If any of those three moves, the abstraction is wrong and not the code.
