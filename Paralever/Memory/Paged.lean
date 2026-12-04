import Paralever.Memory.Flat

/-! # The paged model

Separation known only at page granularity: two virtual addresses are separated when they fall in
different pages, exactly as a page table that resolves a frame but not an offset. Sound but *not*
precise — two addresses in one page are never separated, even when they differ.
It exists to make the precision axis of `docs/extending/memory-model.md` § 4 executable rather than
rhetorical: the theorem is equally true here, the verdict is not.
-/

namespace Paralever

/-- **Pages of `p` addresses.** `addr` is the identity, so nothing is aliased; only the analysis is
coarse. -/
@[instance_reducible]
def paged (p : Nat) : MemModel where
  addr := id
  MemSep l k := l / p ≠ k / p
  memSepB l k := l / p != k / p
  memSepB_iff := bne_iff_ne
  memSep_addr h := by grind
  memSep_symm h := Ne.symm h

/-- Two addresses in one page are not separated, however far apart they are. The whole difference from
`flat`. -/
theorem paged_same_page {p : Nat} {l k : Loc} (h : l / p = k / p) :
    ¬ @MemModel.MemSep (paged p) l k := fun hs => hs h

/-- The paged model is **not** precise once a page holds more than one address: `0` and `1`
differ and are not separated. -/
theorem paged_not_precise {p : Nat} (hp : 2 ≤ p) : ¬ @MemModel.Precise (paged p) := by
  intro hpre
  refine (@MemModel.Precise.memSep_of_ne (paged p) hpre 0 1 (by decide)) ?_
  have h0 : (0 : Nat) / p = 0 := Nat.zero_div p
  have h1 : (1 : Nat) / p = 0 := Nat.div_eq_of_lt (by omega)
  grind

end Paralever
