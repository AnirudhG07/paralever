import Paralever.Core.ParM

/-! # The memory model

A `Loc` is a *virtual* address: what the program writes. An `Addr` is a *physical* address: where
the value actually lives. A model supplies the translation between them (`addr`, the page table)
and a separation relation (`MemSep`, the alias analysis). `get`, `set` and the frame laws are
derived once from those. Rationale: `docs/extending/memory-model.md`.
-/

namespace Paralever

/-! ### Physical memory -/

/-- A physical address. Same carrier as `Loc`, a different role: `Loc` is what the program names,
`Addr` is where that name lands. Distinct abbrevs so a signature says which side of the
translation it is on. -/
abbrev Addr := Nat

/-- The heap: a total map from **physical address** to value. Total on purpose — no allocation, no
partiality, so every read succeeds. -/
abbrev State := Addr → Val

namespace State

/-- `σ` with physical address `a` set to `v`. -/
def update (σ : State) (a : Addr) (v : Val) : State :=
  fun b => if b = a then v else σ b

@[simp, grind .] theorem update_same (σ : State) (a : Addr) (v : Val) :
    σ.update a v a = v := by simp [update]

@[simp, grind .] theorem update_other (σ : State) {a b : Addr} (v : Val) (h : b ≠ a) :
    σ.update a v b = σ b := by simp [update, h]

/-- Writes to distinct physical addresses commute. The sequentialization proof goes through
footprint locality instead; kept because the operations model needs it. -- ref: `docs/extending/atomics.md` -/
theorem update_comm (σ : State) {a₁ a₂ : Addr} (v₁ v₂ : Val) (h : a₁ ≠ a₂) :
    (σ.update a₁ v₁).update a₂ v₂ = (σ.update a₂ v₂).update a₁ v₁ := by
  grind only [update_other, update_same]

theorem ext {σ σ' : State} (h : ∀ a, σ a = σ' a) : σ = σ' := funext h

/-- The `(address, value)` pairs over `[lo, hi)`. -/
def window (σ : State) (lo hi : Nat) : List (Addr × Val) :=
  (List.range' lo (hi - lo)).map (fun a => (a, σ a))

end State

def stateReprWidth : Nat := 16

/-- A heap is a function, so no `Repr` is exhaustive; use `State.window` for any other range. -/
instance : Repr State where
  reprPrec σ _ := repr (σ.window 0 stateReprWidth)

/-! ### The interface -/

/-- **A memory model.** Two independent settings: `addr` is the translation a virtual address
undergoes, and `MemSep` is what the alias analysis can prove about two virtual addresses. `MemSep`
is a parameter rather than `≠` because under aliasing two distinct `Loc`s translate to one `Addr`,
so `l ≠ k` would not give the frame property. `memSep_addr` is the one rule tying the two settings
together: the analysis may be ignorant, but it may not lie.
-- ref: `docs/extending/memory-model.md` § 2 -/
class MemModel where
  /-- The physical address a virtual one translates to; non-injective exactly when the model has
  aliasing. -/
  addr : Loc → Addr
  /-- "These two virtual addresses cannot translate to one physical address." -/
  MemSep : Loc → Loc → Prop
  memSepB : Loc → Loc → Bool
  memSepB_iff : ∀ {l k : Loc}, memSepB l k = true ↔ MemSep l k
  memSep_addr : ∀ {l k : Loc}, MemSep l k → addr l ≠ addr k
  memSep_symm : ∀ {l k : Loc}, MemSep l k → MemSep k l

namespace MemModel

variable [M : MemModel]

instance decMemSep (l k : Loc) : Decidable (MemSep l k) :=
  decidable_of_iff _ memSepB_iff

/-- Translate, then read. -/
@[grind .] def get (σ : State) (l : Loc) : Val := σ (addr l)

/-- Translate, then write. -/
@[grind .] def set (σ : State) (l : Loc) (v : Val) : State := σ.update (addr l) v

theorem memSep_irrefl (l : Loc) : ¬ MemSep l l := fun h => memSep_addr h rfl

/-! #### The frame laws, derived once -/

@[simp, grind .] theorem get_set_same (σ : State) (l : Loc) (v : Val) :
    get (set σ l v) l = v := State.update_same _ _ _

@[simp, grind .] theorem get_set_other {l k : Loc} (σ : State) (v : Val) (h : MemSep l k) :
    get (set σ l v) k = get σ k :=
  State.update_other _ _ (memSep_addr (memSep_symm h))

theorem set_set_comm {l₁ l₂ : Loc} (σ : State) (v₁ v₂ : Val) (h : MemSep l₁ l₂) :
    set (set σ l₁ v₁) l₂ v₂ = set (set σ l₂ v₂) l₁ v₁ :=
  State.update_comm _ _ _ (memSep_addr h)

/-- Two heaps agreeing away from `F` still agree after the same write. Replaces four copies of a
`by_cases`/`simp [State.update]` proof in `Theory/` and `Lib/`. -/
theorem get_set_congr {σ σ' : State} {F : List Loc} (l : Loc) (v : Val)
    (hagree : ∀ x, x ∉ F → get σ x = get σ' x) :
    ∀ x, x ∉ F → get (set σ l v) x = get (set σ' l v) x := by
  intro x hx
  by_cases hc : addr x = addr l
  · simp [get, set, State.update, hc]
  · simpa [get, set, State.update, hc] using hagree x hx

omit M in
/-- Extensionality at **physical** addresses, not virtual ones: a non-injective `addr` leaves
physical addresses outside the image of any `Loc`, and those must agree too. -/
theorem heap_ext {σ σ' : State} (h : ∀ a, σ a = σ' a) : σ = σ' := State.ext h

end MemModel

/-! ### The conditions, as explicit `Prop`s

`ParSeqEq` is discharged by a conjunction of named conditions, one per model. Each is stated as its
own `Prop` so the headline theorem reads as those names rather than one opaque bundle, and each
carries the paper that proposed it.

| condition | `Prop` | where | proposed by |
| --- | --- | --- | --- |
| memory | `MemSound` | here | Landi & Ryder 1992; Calcagno, O'Hearn & Yang 2007 |
| disjointness | `WellFormed` | `Core/Access.lean` | Bernstein 1966 |
| threads | `ThreadSound` | `Threads/Basic.lean` | Köpcke et al. 2024; Hower et al. 2014 |

`MemSound` has two conjuncts, and they are separately attributable.

1. **Separation soundness.** `MemSep l k → addr l ≠ addr k`. `MemSep` is a *must-not-alias*
   relation, so soundness is the under-approximation direction: the analysis may fail to separate
   addresses that really differ, but may never separate two that coincide. This is the safe-
   approximation requirement for pointer analysis.
   -- ref: Landi & Ryder, *A Safe Approximate Algorithm for Interprocedural Pointer Aliasing*,
   PLDI 1992; survey: Hind, *Pointer Analysis: Haven't We Solved This Problem Yet?*, PASTE 2001

2. **Separation symmetry.** `MemSep l k → MemSep k l`. Symmetry of the disjointness relation is an
   axiom of a separation algebra, and is what makes `Separated a b` and `Separated b a`
   interchangeable in the fork algebra.
   -- ref: Calcagno, O'Hearn & Yang, *Local Action and Abstract Separation Logic*, LICS 2007, § 2

The translation `addr : Loc → Addr` itself is CompCert's resolution of a symbolic location to a
concrete address, with aliasing exactly the non-injective case.
-- ref: Leroy, Appel, Blazy & Stewart, *The CompCert Memory Model*, CUP 2014; Leroy & Blazy, JAR 2008

Full discussion: `docs/extending/memory-model.md` § 2. -/

/-- **The memory condition.** Separation is sound (conjunct 1) and symmetric (conjunct 2). A
registered `MemModel` carries both as fields, so `memSound` discharges it for free.
-- ref: Landi & Ryder, PLDI 1992; Calcagno, O'Hearn & Yang, LICS 2007 § 2 -/
def MemSound (addr : Loc → Addr) (MemSep : Loc → Loc → Prop) : Prop :=
  (∀ {l k}, MemSep l k → addr l ≠ addr k) ∧ (∀ {l k}, MemSep l k → MemSep k l)

theorem memSound [M : MemModel] : MemSound M.addr M.MemSep :=
  ⟨MemModel.memSep_addr, MemModel.memSep_symm⟩

/-- **A model with an injective translation and an exact analysis.** `Theory/Nest.lean`,
`Lib/ArrRef.lean` and `Kernels/` prove virtual addresses differ by `Nat` arithmetic, giving `l ≠ k`
and not `MemSep l k`, so they require this. Flat and heap satisfy it; paged does not.
-- ref: `docs/extending/memory-model.md` § 4 -/
class MemModel.Precise [MemModel] : Prop where
  memSep_of_ne : ∀ {l k : Loc}, l ≠ k → MemModel.MemSep l k

namespace MemModel

variable [MemModel] [Precise]

theorem memSep_iff_ne {l k : Loc} : MemSep l k ↔ l ≠ k :=
  ⟨fun h hlk => memSep_irrefl k (hlk ▸ h), Precise.memSep_of_ne⟩

end MemModel

end Paralever
