import ConLecheX86.Prove.Lvl.Zeroness

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

namespace ConLecheX86.Prove.Lvl.Leq

/-! ## The stack area -/

/-- One split below `r`: the `n` bytes at `a` (`a = r - n` on `toNat`) and the area below them. -/
theorem msplit {lo r a : BitVec 64} {n m : Nat} (hn : lo.toNat + n ≤ r.toNat) (ha : a.toNat = r.toNat - n)
    (hm : m = r.toNat - n - lo.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion a n ∗ memRegion lo m := by
  rw [memRegion_split_below hn, hm]
  have e : r - BitVec.ofNat 64 n = a := by
    apply BitVec.eq_of_toNat_eq
    rw [ha, BitVec.toNat_sub_of_le]
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := r.isLt; omega)]
    · rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := r.isLt; omega)]; omega
  rw [e]

theorem toNat_sub_k {T : BitVec 64} {k : Nat} (hk : k ≤ T.toNat) : (T - BitVec.ofNat 64 k).toNat = T.toNat - k := by
  have hT := T.isLt
  rw [BitVec.toNat_sub_of_le]
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk

theorem toNat_add_k {r : BitVec 64} {k : Nat} (hk : r.toNat + k < 2 ^ 64) :
    (r + BitVec.ofNat 64 k).toNat = r.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt hk]

/-- The function's frame at the top of the stack area: four saved words and 24 bytes of locals. -/
theorem split56 {lo T : BitVec 64} (h : lo.toNat + 56 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion (T - 24#64) 8 ∗ memRegion (T - 32#64) 8 ∗ memRegion (T - 56#64) 24 ∗
      memRegion lo ((T - 56#64).toNat - lo.toNat) := by
  have e8 : (T - 8#64).toNat = T.toNat - 8 := toNat_sub_k (by omega)
  have e16 : (T - 16#64).toNat = T.toNat - 16 := toNat_sub_k (by omega)
  have e24 : (T - 24#64).toNat = T.toNat - 24 := toNat_sub_k (by omega)
  have e32 : (T - 32#64).toNat = T.toNat - 32 := toNat_sub_k (by omega)
  have e56 : (T - 56#64).toNat = T.toNat - 56 := toNat_sub_k (by omega)
  rw [msplit (a := T - 8#64) (n := 8) (m := (T - 8#64).toNat - lo.toNat) (by omega) e8 (by omega),
    msplit (r := T - 8#64) (a := T - 16#64) (n := 8) (m := (T - 16#64).toNat - lo.toNat) (by omega)
      (by omega) (by omega),
    msplit (r := T - 16#64) (a := T - 24#64) (n := 8) (m := (T - 24#64).toNat - lo.toNat) (by omega)
      (by omega) (by omega),
    msplit (r := T - 24#64) (a := T - 32#64) (n := 8) (m := (T - 32#64).toNat - lo.toNat) (by omega)
      (by omega) (by omega),
    msplit (r := T - 32#64) (a := T - 56#64) (n := 24) (m := (T - 56#64).toNat - lo.toNat) (by omega)
      (by omega) (by omega)]

/-- The same frame seen from a cut at `rsp = r` (the entry's `rsp` is `r + 56`): the four saved words at
`r + 48`, `r + 40`, `r + 32`, `r + 24`, the 24 bytes of locals at `r`, the area below `r`. -/
theorem frame56 {lo r : BitVec 64} (h : lo.toNat + 56 ≤ (r + 56#64).toNat) (hr : r.toNat + 56 < 2 ^ 64) :
    memRegion lo ((r + 56#64).toNat - lo.toNat) = memRegion (r + 48#64) 8 ∗ memRegion (r + 40#64) 8 ∗
      memRegion (r + 32#64) 8 ∗ memRegion (r + 24#64) 8 ∗ memRegion r 24 ∗
      memRegion lo (r.toNat - lo.toNat) := by
  have e56 : (r + 56#64).toNat = r.toNat + 56 := toNat_add_k hr
  have e48 : (r + 48#64).toNat = r.toNat + 48 := toNat_add_k (by omega)
  have e40 : (r + 40#64).toNat = r.toNat + 40 := toNat_add_k (by omega)
  have e32 : (r + 32#64).toNat = r.toNat + 32 := toNat_add_k (by omega)
  have e24 : (r + 24#64).toNat = r.toNat + 24 := toNat_add_k (by omega)
  rw [msplit (a := r + 48#64) (n := 8) (m := (r + 48#64).toNat - lo.toNat) (by omega) (by omega) (by omega),
    msplit (r := r + 48#64) (a := r + 40#64) (n := 8) (m := (r + 40#64).toNat - lo.toNat) (by omega)
      (by omega) (by omega),
    msplit (r := r + 40#64) (a := r + 32#64) (n := 8) (m := (r + 32#64).toNat - lo.toNat) (by omega)
      (by omega) (by omega),
    msplit (r := r + 32#64) (a := r + 24#64) (n := 8) (m := (r + 24#64).toNat - lo.toNat) (by omega)
      (by omega) (by omega),
    msplit (r := r + 24#64) (a := r) (n := 24) (m := r.toNat - lo.toNat) (by omega) (by omega) (by omega)]

end ConLecheX86.Prove.Lvl.Leq
