# Atomics, locks, and the road past Bernstein

Why `par_seq_eq`'s hypothesis is disjointness today, what the hypothesis would have to become to
admit atomics and locks, and the order in which to do it. Nothing here is implemented. This file
exists so that when it is, every piece traces to a recorded decision.

This is the **second** of the two planned generalizations. The first, abstracting the memory model
so that stacks, blocks, pages and address translation are instances rather than rewrites, is
`docs/extending/memory-model.md`, and it should be done before this one: it is confined to four files and has a
trivial conservativity check. The two are orthogonal — one abstracts *where* an action acts, the
other *how two actions interact* — and `docs/extending/memory-model.md` §5 sets out the third axis, memory
consistency, which neither of them touches.

Companion reading: `docs/theory/theory.md` §10 (alternatives), `docs/theory/papers.md` §3 (escape hatches),
`docs/theory/semantics.md` (grainless `wrong`), `docs/proving/equivalence.md` (`AgreeOn` vs `AgreeParSeq`).

## 1. What the theorem says, exactly

```lean
def ParSeqEq {α : Type} (p q : ParM α) (σ : State) : Prop :=
  ∀ r σ', Reaches (.run p σ) (.run (.pure r) σ') ↔ Reaches (.run q σ) (.run (.pure r) σ')
```

The quantification is over **pairs** — a result `r` and a final heap `σ'` — and the connective is
an `Iff`, so the two programs reach the same set of outcomes, neither more nor fewer. The pair is
what makes the next section's distinction sharp.

## 2. Mutual exclusion is not determinism

A lock does not make a program deterministic. Two threads running `lock; x := x + 1; unlock` leave
the same heap under either order, because the bodies commute. Two threads running `lock; x := x * 2;
unlock` and `lock; x := x + 1; unlock` do not, and no amount of locking repairs that: the final
value is `2(x+1)` or `2x+1` depending on who went first.

What a lock buys is the right to choose the *granularity* at which commutativity must be shown. A
lock acquire is a right mover, because no other thread's later step can modify that lock; a release
is a left mover, for the mirror reason; so a critical section has the shape `R*·A?·L*` and collapses
to a single atomic action. Once collapsed, the question is again whether those actions commute.
-- ref: Lipton CACM 1975; Kragl, *Verifying Concurrent Programs* (thesis); Civl, FMCAD 2021

Commutativity is therefore the currency at every level. Disjointness, atomics and locks are three
ways of paying it, and the generalization is one generalization, not three features.

## 3. When does `ParSeqEq` survive an atomic?

Take a read-modify-write executed in one step: read the cell, apply `f`, write it back, hand the
**old** value to the continuation. Two threads each perform `fetch_add 1` on a counter holding `0`.

```text
          heap                results
par:      c ↦ 2               (0, 1)  or  (1, 0)    -- depends on schedule
seq:      c ↦ 2               (0, 1)                -- left-to-right only
```

The heap agrees, because addition commutes. The result pair does not. `ParSeqEq` demands both, so
it is **false** here, and would stay false however commutative the operation is.

The condition under which it survives is sharper than "the operations commute":

> `ParSeqEq` holds across an atomic region when the operations commute **and** the value each
> read-modify-write returns is not observed.

Which is the common case in practice. A CUDA histogram or reduction writes `atomicAdd(&bin[i], 1)`
and discards the result; the continuation is constant, both sides return `unit`, and the pair
collapses to the heap. A `fetch_add` whose result is kept — a ticket allocator, a work-stealing
index — observes the schedule by construction and cannot satisfy any equality that fixes the result.

This is the general shape of the relaxation, not a special case. CommCSL makes the same move and
names it: commutativity is required only for *the abstraction of the shared data that reaches the
observable output*, and abstract commutativity holds of far more operations than plain
commutativity. -- ref: Eilers, Dardinier, Müller, PLDI 2023 (soundness in Isabelle/HOL, AFP entry
`CommCSL`)

So the conclusion becomes a lattice rather than a single verdict:

| hypothesis | conclusion | existing name |
| --- | --- | --- |
| Bernstein disjointness | result and heap | `ParSeqEq` |
| commuting atomics, result discarded | result and heap | `ParSeqEq` |
| commuting atomics, result observed | heap only | `AgreeOn` |
| ownership transfer (locks, general) | neither; refinement at best | — |

Printing two verdicts is more honest than printing one weakened one, which is the same reason
`Lang/Verdict.lean` already separates `this heap` from `any heap`.

## 4. What changes in `ParM`

One constructor, executed in a single `step`:

```text
rmw : Loc → Op → (Val → ParM α) → ParM α
```

An **enumerated** `Op`, not a `Val → Val`. Commutativity of arbitrary functions is undecidable; over
a finite tag set it is a table, so `decide` keeps working and the project's untrusted-search-checked-
by-replay discipline is unaffected. `add`, `sub`, `min`, `max`, `and`, `or` commute; `swap` and
`cas` do not.

Consequences, in dependency order:

1. **`Label` gains a third case.** Today `read | write`, with `racing` firing on a same-cell pair
   containing a write. An `rmw` is a write by that definition, so two counter increments would race
   and abort — the opposite of the intent. The relation must become: `rmw`/`rmw` at one cell does
   not race, `rmw` against a plain `read` or `write` does.
2. **Footprints split three ways.** `Core/Access.lean`'s `Indep` is three disjointness clauses over
   reads and writes. It gains an atomic set, disjoint from both plain sets, free to overlap itself.
3. **The induction principles grow a case.** `ParM.inductionOn` and `ParM.mutualInduction` are
   hand-written because Lean's `induction` refuses `ParM` (`CLAUDE.md` § Facts you must not forget,
   item 5), so every proof in `Theory/` picks up an obligation.
4. **Reynolds stops covering the atomic cells.** The grainless argument — every real race goes to an
   absorbing `wrong`, so the atomic grain is irrelevant — is why `step` may be as coarse as it is.
   Adding `rmw` *chooses* a grain for those cells and inherits the granularity question for them.
   -- ref: Reynolds FSTTCS 2004; follow-up Brookes, CONCUR 2011

## 5. The order of work

Four steps. Each ships something, and only the first touches `Theory/`.

### Step 1 — factor the theorem through commutativity

Introduce an abstract relation `Commutes` on actions, reprove `Theory/WellFormedCanonical.lean`'s
`wellFormed_canonical` against it, and prove one lemma: `Indep → Commutes`. The current theorem
returns as a corollary with its statement unchanged, `wfB` is untouched, and every example keeps its
proof.

This is the whole of the conservativity requirement, obtained once rather than per feature. It is
also the only invasive step, which is why it goes first and alone.

```text
                 Commutes  ────────── the hypothesis the core proof needs
                 ╱    │    ╲
            Indep   atomic   mover
          (today)  op table  R*·A?·L*
```

### Step 2 — make barrier-phase composition route-agnostic

Real CUDA mixing is temporal, not spatial: a disjoint-write phase, `__syncthreads()`, a shared-memory
phase, a barrier, an atomic reduction at the end. Phases need composition, not a combination rule,
and the scaffolding is already here — `pipeline_par_seq_eq` (`Lang/Core/Prog.lean:870`), `phases`
and `joinPhases_phases` (`Lang/Core/Analysis.lean:378`, `:388`).

What is missing is that the composition be indifferent to *how* each phase was certified: Bernstein
here, commutativity there, one chain for the whole program. Do this **before** atomics. It is where
the generality actually comes from, and it means a mixed kernel never needs the hard spatial rule.

The barrier semantics worth copying tags arrivals and returns with natural-number generation ids: a
return in generation `g` requires every thread of the group to have an arrival in generation `g`,
with exited threads exempt if their arrivals are in earlier generations. -- ref: *Formalizing PTX in
Lean to Prove GPU Kernel Correctness*, arXiv:2611.04447 §barriers

### Step 3 — atomics as one instance of `Commutes`

§4's constructor, with §3's two-verdict conclusion. Covers reductions, histograms and counters, which
is the large majority of atomic use in real kernels.

### Step 4 — locks, only when a program demands one

Mover annotations on acquire and release; the critical section collapses by `R*·A?·L*`; step 3's
check applies at the coarser grain. Note that reduction's soundness at this generality was proved on
paper for the first time in 2026 and, as far as we can find, is **not mechanized anywhere**. That is
an argument for doing it and an argument for not doing it inside a semester project.
-- ref: Gangamreddypalli, Enea, Qadeer, ESOP 2026, arXiv:2601.13341; Flanagan & Freund, *Mover
Logic*, ECOOP 2024, arXiv:2407.08070

## 6. Where this sits in the field

**GPUVerify** is the closest prior method and the most instructive. Its synchronous, delayed-
visibility semantics reduces a kernel to a *sequential* program via a two-thread reduction — this
project's theorem, by another route. The load-bearing assumption is that **barriers are the only
synchronization**, so a race-free kernel is deterministic and one canonical schedule suffices.
Atomics are precisely what breaks it. We are attacking the known wall of the dominant GPU technique,
not an unexplored one. -- ref: Betts et al., OOPSLA 2012; TOPLAS 2015

**Faial** abstracts kernels into memory access protocols — behavioral types over shared memory — and
is compositional, with mechanized proofs and a formal CUDA subset called BabyCUDA. `.prl` plays the
same role here. -- ref: Cogumbreiro, Lange, Liew, Zicarelli, CAV 2021; FMSD 2023

**DPJ** is the design ancestor: region-based effects, deterministic by default. Its `commutative`
annotation is a programmer assertion the compiler takes on trust, and the literature records that
DPJ offers no means to prove it. Deciding commutativity over an enumerated operation set, in the
kernel, is the gap. -- ref: Bocchino et al., OOPSLA 2009

**Two things not to duplicate.** *All for One and One for All* (POPL 2026, mechanized in Rocq on
Iris) splits the precondition at `par` into separated footprints and formalizes "it suffices to show
that one terminating execution is safe" — but proves schedule-independent **safety**, not an output
equality. The equality is this project's differentiator and the paper should say so.
-- ref: arXiv:2511.23283

*Formalizing PTX in Lean* already models PTX axiomatically in Lean 4 with Mathlib, no `sorry`, nine
kernels proved — but proves per-kernel postconditions, not parallel–sequential equality. Borrow its
barriers; do not build a PTX model. -- ref: arXiv:2611.04447

## 7. The caveat to state rather than hide

PTX is weakly ordered with *scoped* synchronization and, unlike HRF and HSA, does not declare racy
programs illegal. A one-step `rmw` models a sequentially consistent atomic, which corresponds to a
device-scope atomic with the right ordering qualifier. That is an assumption at the interface between
this model and real hardware, and it belongs in Limitations.
-- ref: Lustig, Sahasrabuddhe, Giroux, ASPLOS 2019; Lustig, Cooksey, Giroux, ISCA 2022
