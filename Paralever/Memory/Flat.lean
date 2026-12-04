import Paralever.Memory.Separated

/-! # The flat model

Identity translation, and two virtual addresses are separated exactly when they differ. This is the memory the
project had before the model became a parameter, so it is the conservativity instance: every
theorem and every corpus verdict must be unchanged under it. Rationale: `docs/extending/memory-model.md` § 3.
-/

namespace Paralever

/-- **The flat heap.** `addr` is the identity, so virtual and physical coincide, and `MemSep` is
inequality, so nothing is lost to imprecision. -/
@[instance_reducible]
def flat : MemModel where
  addr := id
  MemSep l k := l ≠ k
  memSepB l k := l != k
  memSepB_iff := bne_iff_ne
  memSep_addr h := h
  memSep_symm h := Ne.symm h

/-- The flat model is precise: distinct virtual addresses are always separated. This is what `Theory/Nest.lean`,
`Lib/ArrRef.lean` and `Kernels/` need, and it is why their arithmetic proofs survive. -/
instance flat_precise : @MemModel.Precise flat :=
  @MemModel.Precise.mk flat (fun h => h)

section
attribute [local instance] flat

/-- Under the flat model, reading is applying the heap directly — the pre-refactor behaviour. -/
theorem flat_get (σ : State) (l : Loc) : MemModel.get σ l = σ l := rfl

/-- Under the flat model, writing is `State.update` directly — the pre-refactor behaviour. -/
theorem flat_set (σ : State) (l : Loc) (v : Val) : MemModel.set σ l v = σ.update l v := rfl

/-- Under the flat model, separation is inequality. -/
theorem flat_memSep (l k : Loc) : MemModel.MemSep l k ↔ l ≠ k := Iff.rfl

/-- Under the flat model, `Separated` is exactly the old list disjointness. -/
theorem flat_separated (a b : List Loc) :
    MemModel.Separated a b ↔ ∀ l, l ∈ a → l ∈ b → False :=
  MemModel.separated_iff_no_common a b

end

end Paralever
