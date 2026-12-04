import Paralever.Memory.Flat

/-! # An aliasing model

A mirror region: virtual addresses at or above `b` translate to the physical address `b` below
them, so `l` and `l + b` are two names for one location — the `mmap`-the-same-frame-twice case.
The witness that `≠` would be unsound as a separation relation — here `0 ≠ b`
holds and separation does not, and a write through one name *is* visible through the other.
-/

namespace Paralever

/-- Below `b` the translation is the identity; at or above `b` it maps `l` to `l - b`, so `l` and `l + b` are two virtual addresses for one physical one. -/
def mirrorAddr (b : Nat) (l : Loc) : Loc := if l < b then l else l - b

@[instance_reducible]
def mirrored (b : Nat) : MemModel where
  addr := mirrorAddr b
  MemSep l k := mirrorAddr b l ≠ mirrorAddr b k
  memSepB l k := mirrorAddr b l != mirrorAddr b k
  memSepB_iff := bne_iff_ne
  memSep_addr h := h
  memSep_symm h := Ne.symm h

theorem mirror_alias {b : Nat} (hb : 0 < b) : mirrorAddr b 0 = mirrorAddr b b := by
  simp [mirrorAddr, hb]

/-- `0` and `b` are distinct virtual addresses and are **not** separated. -/
theorem mirrored_not_memSep {b : Nat} (hb : 0 < b) : ¬ @MemModel.MemSep (mirrored b) 0 b :=
  fun h => h (mirror_alias hb)

/-- So the model is not precise — which is exactly the aliasing case `≠` would have got wrong. -/
theorem mirrored_not_precise {b : Nat} (hb : 0 < b) : ¬ @MemModel.Precise (mirrored b) := by
  intro hpre
  exact mirrored_not_memSep hb
    (@MemModel.Precise.memSep_of_ne (mirrored b) hpre 0 b (Nat.ne_of_lt hb))

/-- A write through one virtual address is visible through the other: the frame law would be *false* if these
names counted as separated. -/
theorem mirrored_write_visible {b : Nat} (hb : 0 < b) (σ : State) (v : Val) :
    @MemModel.get (mirrored b) (@MemModel.set (mirrored b) σ 0 v) b = v := by
  show (σ.update (mirrorAddr b 0) v) (mirrorAddr b b) = v
  rw [← mirror_alias hb]
  exact State.update_same _ _ _

end Paralever
