import Paralever.Memory.Default
import Paralever.Memory.Paged
import Paralever.Memory.Alias
import Paralever.Core.Access

/-! # Executable checks for the memory model

Three things are gated here: that the flat model reproduces the pre-refactor heap exactly, that the
choice of model changes the *verdict* and not the theorem, and that `≠` would have been unsound
under aliasing. `decide`/`rfl` only — never `native_decide`, which would add `Lean.ofReduceBool` to
the axiom set. Rationale: `docs/extending/memory-model.md`. -/

namespace Paralever.Test.Memory

open Paralever MemModel

def σ0 : State := fun _ => Val.int 0

/-! ### Conservativity: the flat model is the old heap

The registered default is `flat`, so the unqualified operations below are the ones `Core/` uses. -/

example (σ : State) (l : Loc) : get σ l = σ l := rfl
example (σ : State) (l : Loc) (v : Val) : set σ l v = σ.update l v := rfl

#guard memSepB 3 4
#guard !memSepB 3 3
#guard separatedB [0, 1, 2] [3, 4]
#guard !separatedB [0, 1, 2] [2, 3]

/-- `Separated` is the old list disjointness, which is why every existing theorem survives. -/
example (a b : List Loc) : Separated a b ↔ ∀ l, l ∈ a → l ∈ b → False := flat_separated a b

/-! ### The frame laws hold in each model -/

example (σ : State) (v : Val) : get (set σ 7 v) 7 = v := get_set_same σ 7 v
example (σ : State) (v : Val) : get (set σ 7 v) 9 = get σ 9 := get_set_other σ v (by decide)

example (σ : State) (v : Val) : @get (paged 64) (@set (paged 64) σ 7 v) 7 = v :=
  @get_set_same (paged 64) σ 7 v
example (σ : State) (v : Val) :
    @get (paged 64) (@set (paged 64) σ 7 v) 200 = @get (paged 64) σ 200 :=
  @get_set_other (paged 64) 7 200 σ v (by decide)

example (σ : State) (v : Val) : @get (mirrored 1024) (@set (mirrored 1024) σ 7 v) 7 = v :=
  @get_set_same (mirrored 1024) σ 7 v

/-! ### Precision depends on the model, the theorem does not

`0` and `1` are separated under `flat` and not under `paged 64`, so a two-thread program that
`indepB` accepts under one is refused under the other. The equivalence theorem is equally true in
both; only the verdict moves. -/

#guard memSepB 0 1
#guard !(@memSepB (paged 64) 0 1)
#guard @memSepB (paged 64) 0 64

example : ¬ @MemSep (paged 64) 0 1 := paged_same_page (by decide)
example : ¬ @MemModel.Precise (paged 64) := paged_not_precise (by decide)

/-! ### Aliasing: why separation is not `≠`

Under `mirrored 1024`, the names `0` and `1024` are distinct and translate to one physical address. A model that used
`≠` would declare them separated and the frame law would be false. -/

#guard (0 : Loc) != 1024
#guard !(@memSepB (mirrored 1024) 0 1024)

example : ¬ @MemSep (mirrored 1024) 0 1024 := mirrored_not_memSep (by decide)
example : ¬ @MemModel.Precise (mirrored 1024) := mirrored_not_precise (by decide)

/-- The write *is* visible through the other name — the anti-vacuity witness. -/
example (σ : State) (v : Val) : @get (mirrored 1024) (@set (mirrored 1024) σ 0 v) 1024 = v :=
  mirrored_write_visible (by decide) σ v

/-! ### No `sorryAx`, no `Classical.choice`, no `ofReduceBool` -/

/-- info: 'Paralever.MemModel.get_set_other' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MemModel.get_set_other

end Paralever.Test.Memory
