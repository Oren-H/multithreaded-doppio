import ConLecheX86.Prove.F0.LayoutCapM

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F0.Layout (nb hotLimit)

namespace ConLecheX86.F2.Prove.F0.TappLimit

/-- T_APP's count limit and home range at log `lg`: `cap - cap/8 - cap/16`, `cap = 2^lg`. -/
def tappLimit (lg : Nat) : Nat := 2 ^ lg - 2 ^ lg / 8 - 2 ^ lg / 16

/-- T_APP's limit lies below the capacity once there are at least 8 slots. -/
theorem tappLimit_lt (lg : Nat) (h : 3 ≤ lg) : tappLimit lg < 2 ^ lg := by
  have h8 : 8 ≤ 2 ^ lg := Nat.pow_le_pow_right (n := 2) (by decide) h
  unfold tappLimit
  generalize 2 ^ lg = n at *
  omega

/-- T_APP's mark: `hotLimit lg - hotLimit lg / 4` on the small map (`q = true`), the limit on the full map. -/
def tappMark (q : Bool) (lg : Nat) : Nat := if q then hotLimit lg - hotLimit lg / 4 else tappLimit lg

/-- The empty T_APP image at `base` with `2^lg` zero slots, count 0, limit `tappLimit lg`, its homes 1 to 3 in the first `near` places. -/
def tapp0 (base : BitVec 64) (lg near : Nat) : HotImg := ⟨base, lg, 0, tappLimit lg, List.replicate (2 ^ lg) 0, near⟩

/-- The full map's sequence on `rdx = r8 = 2^L`: `shrq $3, %r8; subq %r8, %rdx; shrq %r8; subq %r8, %rdx`. -/
theorem tlim_eq {L : Nat} (h : L < 64) :
    nb (2 ^ L) - nb (2 ^ L) >>> 3 - nb (2 ^ L) >>> 3 >>> 1 = nb (tappLimit L) := by
  have hP : 2 ^ L < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h
  unfold tappLimit
  generalize 2 ^ L = n at hP ⊢
  have hx : (nb n).toNat = n := by simp only [nb, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hP
  have ha : (nb n >>> 3).toNat = n / 8 := by rw [BitVec.toNat_ushiftRight, hx, Nat.shiftRight_eq_div_pow]
  have hb : (nb n >>> 3 >>> 1).toNat = n / 16 := by
    rw [BitVec.toNat_ushiftRight, ha, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have h1 : (nb n - nb n >>> 3).toNat = n - n / 8 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha, hx]; omega), hx, ha]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hb, h1]; omega), h1, hb]
  have hlt : n - n / 8 - n / 16 < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) hP
  simp only [nb, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hlt]

/-- The full map's sequence when the two shifts are one (`>>> 4`). -/
theorem tlim_eq' {L : Nat} (h : L < 64) :
    nb (2 ^ L) - nb (2 ^ L) >>> 3 - nb (2 ^ L) >>> 4 = nb (tappLimit L) := by
  have hP : 2 ^ L < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h
  unfold tappLimit
  generalize 2 ^ L = n at hP ⊢
  have hx : (nb n).toNat = n := by simp only [nb, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hP
  have ha : (nb n >>> 3).toNat = n / 8 := by rw [BitVec.toNat_ushiftRight, hx, Nat.shiftRight_eq_div_pow]
  have hb : (nb n >>> 4).toNat = n / 16 := by rw [BitVec.toNat_ushiftRight, hx, Nat.shiftRight_eq_div_pow]
  have h1 : (nb n - nb n >>> 3).toNat = n - n / 8 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha, hx]; omega), hx, ha]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hb, h1]; omega), h1, hb]
  have hlt : n - n / 8 - n / 16 < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) hP
  simp only [nb, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hlt]

/-- The small map's step back to the old limit (`movq %rdx, %rcx; subq %r8, %rcx`): `hotLimit L`. -/
theorem tback_eq {L : Nat} (h4 : 4 ≤ L) (h : L < 64) :
    nb (tappLimit L) - nb (2 ^ L) >>> 3 >>> 1 = nb (hotLimit L) := by
  have hP : 2 ^ L < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h
  have hk : 2 ^ L = 2 ^ (L - 4) * 16 := by
    rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add]; congr 1; omega
  unfold tappLimit hotLimit
  simp only [Layout.EL_LOAD_SHIFT, Nat.reducePow]
  rw [hk] at hP ⊢
  generalize 2 ^ (L - 4) = k at hP ⊢
  have hx : (nb (k * 16 - k * 16 / 8 - k * 16 / 16)).toNat = k * 16 - k * 16 / 8 - k * 16 / 16 := by
    simp only [nb, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) hP)
  have hb : (nb (k * 16) >>> 3 >>> 1).toNat = k * 16 / 16 := by
    have h0 : (nb (k * 16)).toNat = k * 16 := by simp only [nb, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hP
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, h0, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hb, hx]; omega), hx, hb]
  have hlt : k * 16 - k * 16 / 4 < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) hP
  simp only [nb, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hlt]
  omega

/-- The small map's step back when the two shifts are one (`>>> 4`). -/
theorem tback_eq' {L : Nat} (h4 : 4 ≤ L) (h : L < 64) :
    nb (tappLimit L) - nb (2 ^ L) >>> 4 = nb (hotLimit L) := by
  have hP : 2 ^ L < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h
  have hk : 2 ^ L = 2 ^ (L - 4) * 16 := by
    rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add]; congr 1; omega
  unfold tappLimit hotLimit
  simp only [Layout.EL_LOAD_SHIFT, Nat.reducePow]
  rw [hk] at hP ⊢
  generalize 2 ^ (L - 4) = k at hP ⊢
  have hx : (nb (k * 16 - k * 16 / 8 - k * 16 / 16)).toNat = k * 16 - k * 16 / 8 - k * 16 / 16 := by
    simp only [nb, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) hP)
  have hb : (nb (k * 16) >>> 4).toNat = k * 16 / 16 := by
    have h0 : (nb (k * 16)).toNat = k * 16 := by simp only [nb, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hP
    rw [BitVec.toNat_ushiftRight, h0, Nat.shiftRight_eq_div_pow]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hb, hx]; omega), hx, hb]
  have hlt : k * 16 - k * 16 / 4 < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) hP
  simp only [nb, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hlt]
  omega

end ConLecheX86.F2.Prove.F0.TappLimit
