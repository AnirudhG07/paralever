import Paralever.Threads.Boxed

/-! # The imprecise model

Every scope above the thread groups the whole index space. The laws hold, so nothing it is used to
prove is wrong — it simply reports two threads as sharing a group when the hardware would not, the
way `Memory/Paged.lean` reports two addresses as possibly-equal. It exists so the precision axis is
executable: `boxed` and `coarse` decide the same pair differently, and a theorem that depended on
the difference would not be a theorem. Rationale: `docs/threading/thread-model.md` § 3.
-/

namespace Paralever

open Paralever.Box

/-- **Everything shares until the bottom.** Below `dims.length` the group is the whole space; at and
past it the group is one thread, which is what `shares_bot` demands. The cut must be `<`, not `=`:
scopes past `dims.length` still have to separate threads or `shares_mono` would fail. -/
@[instance_reducible]
def coarse (ns : List Nat) : ThreadModel where
  dims := ns
  Shares k p q := if k < ns.length then True else p = q
  sharesB k p q := if k < ns.length then true else p == q
  sharesB_iff {k p q} := by by_cases h : k < ns.length <;> simp [h]
  shares_refl {k p} := by by_cases h : k < ns.length <;> simp [h]
  shares_symm {k p q} := by by_cases h : k < ns.length <;> simp [h] <;> exact Eq.symm
  shares_trans {k p q r} := by
    by_cases h : k < ns.length <;> simp [h]
    intro h₁ h₂; exact h₁.trans h₂
  -- the only real case: `k'` at or past the bottom forces `k` there too, so both sides are equality
  shares_mono {k k' p q} hle h := by
    by_cases h' : k' < ns.length
    · simp [h']
    · have hk : ¬ k < ns.length := Nat.not_lt.2 (Nat.le_trans (Nat.not_lt.1 h') hle)
      simp only [hk, ite_false] at h; simpa [h'] using h
  shares_bot {p q} _ _ h := by simpa using h

end Paralever
