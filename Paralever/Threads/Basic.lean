import Paralever.Theory.Box

/-! # The thread model

A `Tid` is a coordinate in an index space: `[blockIdx.y, blockIdx.x, threadIdx.y, threadIdx.x]` and
the like. A `Scope` is a level of the hierarchy that index space is grouped by, coarse first. A
model supplies the grouping (`Shares`) and the shape it ranges over (`dims`); the derived lemmas
and the barrier split come from the laws, not from the instance. Rationale: `docs/threading/thread-model.md`.

**Thread aliasing is safe; memory aliasing is not.** `Memory/Basic.lean` needs `addr : Loc → Addr`
because two virtual names landing on one cell breaks the frame law. Two virtual threads landing on
one core are merely sequentialized, which refines a schedule `ParSeqEq` already quantifies over, so
there is no virtual/physical split here and adding one would be vacuous.
-- ref: `docs/threading/thread-model.md` § 1 -/

namespace Paralever

open Paralever.Box

/-- A thread's coordinate in `dims`, outermost level first. -/
abbrev Tid := List Nat

/-- A level of the hierarchy: `0` is the whole index space, `dims.length` is the single thread.
Larger is finer, so `shares_mono` runs downward. -/
abbrev Scope := Nat

/-! ### The interface -/

/-- **A thread model.** `dims` is the index space and `Shares k` is the grouping at level `k`:
"these two threads are in one group at scope `k`", which is what a barrier at that scope
synchronizes and what a buffer at that scope is replicated across.

`Shares` is a parameter rather than prefix equality for the same reason `MemSep` is a parameter
rather than `≠`: a warp is a group that no prefix of the coordinate names, and a deliberately
imprecise model is a group that is coarser than the hardware's. The laws below are what the
barrier split consumes; an instance may be ignorant, but it may not lie.
-- ref: `docs/threading/thread-model.md` § 2 -/
class ThreadModel where
  /-- The index space the model's coordinates range over. -/
  dims : List Nat
  /-- "These two threads share a group at scope `k`." -/
  Shares : Scope → Tid → Tid → Prop
  sharesB : Scope → Tid → Tid → Bool
  sharesB_iff : ∀ {k : Scope} {p q : Tid}, sharesB k p q = true ↔ Shares k p q
  shares_refl : ∀ {k : Scope} {p : Tid}, Shares k p p
  shares_symm : ∀ {k : Scope} {p q : Tid}, Shares k p q → Shares k q p
  shares_trans : ∀ {k : Scope} {p q r : Tid}, Shares k p q → Shares k q r → Shares k p r
  /-- **Scope inclusion**: sharing a fine group implies sharing every coarser one. -/
  shares_mono : ∀ {k k' : Scope} {p q : Tid}, k' ≤ k → Shares k p q → Shares k' p q
  /-- **The thread is the finest resource**: at the bottom scope a group is one thread. Restricted
  to points of `dims`, since a coordinate outside the box names no thread. -/
  shares_bot : ∀ {p q : Tid}, InBox dims p → InBox dims q → Shares dims.length p q → p = q

namespace ThreadModel

variable [T : ThreadModel]

instance decShares (k : Scope) (p q : Tid) : Decidable (Shares k p q) :=
  decidable_of_iff _ sharesB_iff

/-- The coarsest scope groups everything, by `shares_mono` from reflexivity. -/
theorem shares_top {p q : Tid} (h : Shares (T.dims.length) p q) : Shares 0 p q :=
  shares_mono (Nat.zero_le _) h

/-- Distinct threads are separated at the bottom scope — the contrapositive of `shares_bot`, and
the form `SpaceSound` consumes: it is a *failure* to share that a per-group buffer separates on. -/
theorem not_shares_bot {p q : Tid} (hp : InBox T.dims p) (hq : InBox T.dims q) (hne : p ≠ q) :
    ¬ Shares T.dims.length p q :=
  fun h => hne (shares_bot hp hq h)

/-- Not sharing at a coarse scope rules out sharing at every finer one. The direction a barrier
argument uses: two threads the grid does not group are not grouped by any block either. -/
theorem not_shares_of_not_shares_le {k k' : Scope} {p q : Tid}
    (hle : k' ≤ k) (h : ¬ Shares k' p q) : ¬ Shares k p q :=
  fun hk => h (shares_mono hle hk)

/-- `sharesB` is the decision procedure, so its `false` is a real refutation. -/
theorem not_shares_of_sharesB_false {k : Scope} {p q : Tid} (h : sharesB k p q = false) :
    ¬ Shares k p q := by
  intro hs
  have := sharesB_iff.2 hs
  simp [h] at this

end ThreadModel

/-! ### The condition, as an explicit `Prop`

`ParSeqEq` is discharged by a conjunction of named conditions, one per model, each stated as its own
`Prop` so the headline theorem reads as those names and each carries the paper that proposed it.
`Memory/Basic.lean` holds the table; this fills its `threads` row.

`ThreadSound` has five conjuncts, separately attributable.

1–3. **The groups partition.** Reflexive, symmetric and transitive, so `Shares k` is an equivalence
   and a scope's groups are its classes. This is the hierarchy of execution resources a kernel is
   scheduled over.
   -- ref: Köpcke, Gorlatch & Steuwer, *Descend: A Safe GPU Systems Programming Language*,
   PLDI 2024, DOI 10.1145/3656411 (arXiv:2305.03448)

4. **Scope inclusion.** A finer group sits inside a coarser one, which is the condition under which
   paired synchronization at two different scopes is still race-free.
   -- ref: Hower, Hechtman, Beckmann, Gaster, Hill, Reinhardt & Wood, *Heterogeneous-Race-Free
   Memory Models*, ASPLOS 2014, pp. 427–440; Hower & Howes, *HRF-Relaxed*, TACO 12(1) 2015

5. **The thread is the finest resource.** At the bottom scope a group has one member, so there is no
   level below the thread at which two coordinates could still be grouped.
   -- ref: the register → thread → warp → block layering of *CUDA au Coq*

Full discussion: `docs/threading/thread-model.md`. -/

/-- **The thread condition.** `Shares` is an equivalence at every scope (conjuncts 1–3), coarser
scopes contain finer ones (conjunct 4), and the bottom scope separates distinct threads of the box
(conjunct 5). A registered `ThreadModel` carries all five as fields, so `threadSound` discharges it
for free.
-- ref: Köpcke et al., PLDI 2024; Hower et al., ASPLOS 2014 -/
def ThreadSound (dims : List Nat) (Shares : Scope → Tid → Tid → Prop) : Prop :=
  (∀ {k : Scope} {p : Tid}, Shares k p p)
∧ (∀ {k : Scope} {p q : Tid}, Shares k p q → Shares k q p)
∧ (∀ {k : Scope} {p q r : Tid}, Shares k p q → Shares k q r → Shares k p r)
∧ (∀ {k k' : Scope} {p q : Tid}, k' ≤ k → Shares k p q → Shares k' p q)
∧ (∀ {p q : Tid}, InBox dims p → InBox dims q → Shares dims.length p q → p = q)

theorem threadSound [T : ThreadModel] : ThreadSound T.dims T.Shares :=
  ⟨ThreadModel.shares_refl, ThreadModel.shares_symm, ThreadModel.shares_trans,
   ThreadModel.shares_mono, ThreadModel.shares_bot⟩

/-- **A model whose groups are exactly the coordinate's prefixes.** `boxed` satisfies it; `warped`
does not, because a warp is cut by division rather than by a level, and `coarse` does not, because
it groups more than the hardware does. The instances that address a per-scope buffer by
`linBox (dims.take k)` require it, since they name a group by a prefix.
-- ref: `docs/threading/thread-model.md` § 4 -/
class ThreadModel.Prefixed [ThreadModel] : Prop where
  shares_iff_take : ∀ {k : Scope} {p q : Tid},
    ThreadModel.Shares k p q ↔ p.take k = q.take k

end Paralever
