import ConLecheX86.Prove.F11.Iota.ListEqForms
import ConLecheX86.Prove.F11.Iota.Code

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Iota.ListLvlEq

variable [XHost] (T : TierI)

/-- The flag word at `0(%rsp)`: `1` when the lengths agree. -/
def flag (x : LL) : BitVec 64 := if x.as.length = x.bs.length then 1#64 else 0#64

/-! ## Arithmetic of the frame (each its own lemma: no `bv_omega` inside a large context) -/

omit [XHost] in
theorem sub8_toNat {r : BitVec 64} (h : 8 ≤ r.toNat) : (r - 8#64).toNat = r.toNat - 8 := by
  have := r.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

omit [XHost] in
theorem sub_8_8 (r : BitVec 64) : r - 8#64 - 8#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem sub_16_8 (r : BitVec 64) : r - 16#64 - 8#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem sub_24_8 (r : BitVec 64) : r - 24#64 - 8#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem sub_32_8 (r : BitVec 64) : r - 32#64 - 8#64 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem add40_sub8 (r : BitVec 64) : r + 40#64 - 8#64 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem add40_sub16 (r : BitVec 64) : r + 40#64 - 16#64 = r + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem add40_sub24 (r : BitVec 64) : r + 40#64 - 24#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem add40_sub32 (r : BitVec 64) : r + 40#64 - 32#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem add40_sub40 (r : BitVec 64) : r + 40#64 - 40#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem add48_eq (r : BitVec 64) : r + 48#64 = r + 40#64 + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem sub40_add40 (r : BitVec 64) : r - 40#64 + 40#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem toNat_sub_k {r : BitVec 64} {k : Nat} (hk : k < 2 ^ 64) (h : k ≤ r.toNat) :
    (r - BitVec.ofNat 64 k).toNat = r.toNat - k := by
  have := r.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hk]; lia

omit [XHost] in
theorem split8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h, sub8_toNat (r := r) (by lia)]

omit [XHost] in
/-- The function's five frame words at the top of the stack area. -/
theorem split40 {lo T : BitVec 64} (h : lo.toNat + 40 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion (T - 24#64) 8 ∗ memRegion (T - 32#64) 8 ∗ memRegion (T - 40#64) 8 ∗
        memRegion lo ((T - 40#64).toNat - lo.toNat) := by
  have h1 : lo.toNat + 8 ≤ (T - 8#64).toNat := by
    rw [toNat_sub_k (by decide) (by lia)]; lia
  have h2 : lo.toNat + 8 ≤ (T - 16#64).toNat := by
    rw [toNat_sub_k (by decide) (by lia)]; lia
  have h3 : lo.toNat + 8 ≤ (T - 24#64).toNat := by
    rw [toNat_sub_k (by decide) (by lia)]; lia
  have h4 : lo.toNat + 8 ≤ (T - 32#64).toNat := by
    rw [toNat_sub_k (by decide) (by lia)]; lia
  rw [split8 (show lo.toNat + 8 ≤ T.toNat by lia), split8 h1, sub_8_8, split8 h2, sub_16_8, split8 h3,
    sub_24_8, split8 h4, sub_32_8]

end ConLecheX86.Prove.F11.Iota.ListLvlEq
