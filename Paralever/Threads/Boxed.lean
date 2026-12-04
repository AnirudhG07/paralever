import Paralever.Threads.Basic

/-! # The prefix model

A thread's coordinate names its group at every level: two threads share a scope-`k` group exactly
when their first `k` coordinates agree. This is the model CUDA, Pallas and Triton all fit, and it
is the conservativity instance — nothing below the index space is grouped, so a program with no
thread structure is unaffected. Rationale: `docs/threading/thread-model.md` § 3.
-/

namespace Paralever

open Paralever.Box

/-- **Groups are coordinate prefixes.** `Shares k` says the outermost `k` levels agree, so scope `0`
is the whole space and scope `dims.length` is one thread. -/
@[instance_reducible]
def boxed (ns : List Nat) : ThreadModel where
  dims := ns
  Shares k p q := p.take k = q.take k
  sharesB k p q := p.take k == q.take k
  sharesB_iff := beq_iff_eq
  shares_refl := rfl
  shares_symm h := h.symm
  shares_trans h₁ h₂ := h₁.trans h₂
  -- a coarser prefix is a prefix of the finer one, so `take_take` collapses it
  shares_mono {k k' p q} hle h := by
    have e : ∀ l : Tid, (l.take k).take k' = l.take k' := by
      intro l; rw [List.take_take, Nat.min_eq_left hle]
    rw [← e p, ← e q, h]
  -- at the bottom scope the prefix is the whole coordinate, by `inBox_length`
  shares_bot {p q} hp hq h := by
    have e : ∀ l, InBox ns l → l.take ns.length = l := by
      intro l hl; rw [← inBox_length ns l hl]; exact List.take_length
    rwa [e p hp, e q hq] at h

/-- `boxed` is the model the `Prefixed` class was named after. -/
instance boxed_prefixed (ns : List Nat) : @ThreadModel.Prefixed (boxed ns) :=
  @ThreadModel.Prefixed.mk (boxed ns) (fun {_ _ _} => Iff.rfl)

/-! ### A scope is a contiguous chunk

The thread model says who shares a group; a program says which list position runs which thread. The
two meet here. Under `boxed` a group at scope `k` is a set of coordinates agreeing on their first
`k` levels, and in row-major order those are exactly the addresses with a common quotient by the
size of the inner box — a run of `prodN (ns.drop k)` consecutive positions. So a scoped barrier can
be compiled by *slicing* a thread list, with no search and no per-pair test.
-- ref: `docs/threading/thread-model.md` § 5 -/

/-- The number of threads in one scope-`k` group. -/
abbrev groupSize (ns : List Nat) (k : Scope) : Nat := prodN (ns.drop k)

/-- Addresses in one scope-`k` group are the addresses with one quotient by `groupSize ns k`. -/
theorem shares_iff_chunk (ns : List Nat) (k : Scope) (hk : k ≤ ns.length) {p q : Tid}
    (hp : InBox ns p) (hq : InBox ns q) :
    (boxed ns).Shares k p q ↔
      linBox ns p / groupSize ns k = linBox ns q / groupSize ns k := by
  -- each coordinate has the box's rank, so its first `k` levels are as long as the box's
  have hlen : ∀ l : Tid, InBox ns l → (ns.take k).length = (l.take k).length := by
    intro l hl; simp [inBox_length ns l hl, Nat.min_eq_left hk]
  -- split box and coordinate at `k`, so `linBox_div` applies to both halves
  have key : ∀ l : Tid, InBox ns l → linBox ns l / groupSize ns k = linBox (ns.take k) (l.take k) := by
    intro l hl
    have hsplit : InBox (ns.take k ++ ns.drop k) (l.take k ++ l.drop k) := by
      rwa [List.take_append_drop, List.take_append_drop]
    have := linBox_div (ns.take k) (ns.drop k) (l.take k) (l.drop k) (hlen l hl)
      (inBox_drop _ _ _ _ (hlen l hl) hsplit)
    rwa [List.take_append_drop, List.take_append_drop] at this
  have htake : ∀ l : Tid, InBox ns l → InBox (ns.take k) (l.take k) := by
    intro l hl
    exact inBox_take _ _ _ (l.drop k) (hlen l hl)
      (by rwa [List.take_append_drop, List.take_append_drop])
  rw [key p hp, key q hq]
  -- the prefix box's addressing is injective, so equal quotients are equal prefixes
  exact ⟨fun h => congrArg _ h,
         fun h => linBox_inj _ _ _ (htake p hp) (htake q hq) h⟩

/-- **The conservative default.** An empty index space has one scope, which is both the whole space
and the single thread, so no program is grouped and no verdict moves. A kernel registers its own
model locally; this is what holds when nothing does. -/
@[instance_reducible]
def unthreaded : ThreadModel := boxed []

end Paralever
