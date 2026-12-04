import Paralever.Memory.Basic

/-! # Separation, lifted to footprints

`MemSep` holds of two virtual addresses; `Separated` holds of two *lists* of them, pairwise. This is what
`Indep` (`Core/Access.lean`) is stated over, replacing plain list disjointness — which is the
special case where the model is precise. Rationale: `docs/extending/memory-model.md` § 2.

Lists rather than finite sets, matching `Footprint`: every use is a membership or a separation
check, so duplicates are harmless and concrete obligations stay `decide`-able.
-/

namespace Paralever

namespace MemModel

variable [MemModel]

/-- **Nothing in `a` can translate to the same physical address as anything in `b`.** Pairwise,
because under aliasing "no common element" is too weak: two *different* virtual addresses can
resolve to one physical one. -/
def Separated (a b : List Loc) : Prop := ∀ l k, l ∈ a → k ∈ b → MemSep l k

/-- Decidable `Separated`. `Separated` is a `∀` with no `Decidable` instance, so concrete checks go
through this and `separatedB_iff`. -/
def separatedB (a b : List Loc) : Bool := a.all (fun l => b.all (fun k => memSepB l k))

/-- `separatedB` decides `Separated`. -/
theorem separatedB_iff (a b : List Loc) : separatedB a b = true ↔ Separated a b := by
  constructor
  · intro h l k hl hk
    have := (List.all_eq_true.mp h) l hl
    exact memSepB_iff.mp ((List.all_eq_true.mp this) k hk)
  · intro h
    refine List.all_eq_true.mpr (fun l hl => List.all_eq_true.mpr (fun k hk => ?_))
    exact memSepB_iff.mpr (h l k hl hk)

namespace Separated

/-- Separation does not depend on which side you call left. -/
theorem symm {a b : List Loc} (h : Separated a b) : Separated b a :=
  fun l k hl hk => memSep_symm (h k l hk hl)

/-- Nothing is separated from an empty footprint. -/
@[simp] theorem nil_right (a : List Loc) : Separated a [] :=
  fun _ _ _ hk => (List.not_mem_nil hk).elim

@[simp] theorem nil_left (b : List Loc) : Separated [] b :=
  fun _ _ hl _ => (List.not_mem_nil hl).elim

/-- Shrinking either side preserves separation — the move that lets a check on *bounds* imply the
fact for the actual footprints. -/
theorem mono_left {a a' b : List Loc} (hsub : ∀ l, l ∈ a' → l ∈ a) (h : Separated a b) :
    Separated a' b := fun l k hl hk => h l k (hsub l hl) hk

theorem mono_right {a b b' : List Loc} (hsub : ∀ k, k ∈ b' → k ∈ b) (h : Separated a b) :
    Separated a b' := fun l k hl hk => h l k hl (hsub k hk)

/-- A separated pair of lists shares no virtual address, whatever the model. The converse needs `Precise`. -/
theorem no_common {a b : List Loc} (h : Separated a b) : ∀ l, l ∈ a → l ∈ b → False :=
  fun l hl hl' => memSep_irrefl l (h l l hl hl')

/-- Appending on the right. -/
theorem append_right {a b c : List Loc} (hb : Separated a b) (hc : Separated a c) :
    Separated a (b ++ c) := by
  intro l k hl hk
  rcases List.mem_append.mp hk with h | h
  · exact hb l k hl h
  · exact hc l k hl h

/-- Appending on the left. -/
theorem append_left {a b c : List Loc} (ha : Separated a c) (hb : Separated b c) :
    Separated (a ++ b) c := by
  intro l k hl hk
  rcases List.mem_append.mp hl with h | h
  · exact ha l k h hk
  · exact hb l k h hk

end Separated

/-- **Under a precise model, separation is exactly "no common address".** The conservativity bridge:
instantiated at the flat model this says `Separated` and the old `Disjoint` agree, which is why
every existing theorem survives the refactor unchanged. -/
theorem separated_iff_no_common [Precise] (a b : List Loc) :
    Separated a b ↔ ∀ l, l ∈ a → l ∈ b → False := by
  constructor
  · exact Separated.no_common
  · intro h l k hl hk
    exact Precise.memSep_of_ne (fun hlk => h l hl (hlk ▸ hk))

end MemModel

end Paralever
