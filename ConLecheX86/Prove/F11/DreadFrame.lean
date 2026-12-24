import X86WP.Heap.Extra
import X86WP.Heap.Region

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.Prove.F11.Dread

/-- One cell of 8 bytes off the bottom of a region, at an offset from `b`. -/
theorem seg8 (b : BitVec 64) (k n : Nat) (h : 8 + n ≤ 2 ^ 64) :
    memRegion (b + BitVec.ofNat 64 k) (8 + n) =
      memRegion (b + BitVec.ofNat 64 k) 8 ∗ memRegion (b + BitVec.ofNat 64 (k + 8)) n := by
  rw [memRegion_split _ 8 n h, BitVec.add_assoc]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

/-- `seg8` at a size `m = 8 + n` named as it stands. -/
theorem seg8' (b : BitVec 64) (k m n : Nat) (hm : m = 8 + n) (h : m ≤ 2 ^ 64) :
    memRegion (b + BitVec.ofNat 64 k) m =
      memRegion (b + BitVec.ofNat 64 k) 8 ∗ memRegion (b + BitVec.ofNat 64 (k + 8)) n := by
  subst hm; exact seg8 b k n h

/-- The stack area below `b + 88`: eleven cells of 8 bytes from `b` up, then the area below `b`. -/
theorem frameUp11 {lo b : BitVec 64} (hlo : lo.toNat ≤ b.toNat) (hb : b.toNat + 88 < 2 ^ 64) :
    memRegion lo ((b + 88#64).toNat - lo.toNat) =
      memRegion b 8 ∗ memRegion (b + 8#64) 8 ∗ memRegion (b + 16#64) 8 ∗ memRegion (b + 24#64) 8 ∗
        memRegion (b + 32#64) 8 ∗ memRegion (b + 40#64) 8 ∗ memRegion (b + 48#64) 8 ∗ memRegion (b + 56#64) 8 ∗
        memRegion (b + 64#64) 8 ∗ memRegion (b + 72#64) 8 ∗ memRegion (b + 80#64) 8 ∗
        memRegion lo (b.toNat - lo.toNat) := by
  have e88 : (b + 88#64).toNat = b.toNat + 88 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [e88, show b.toNat + 88 - lo.toNat = (b.toNat - lo.toNat) + 88 by lia,
    memRegion_split _ _ _ (by lia)]
  have eb : lo + BitVec.ofNat 64 (b.toNat - lo.toNat) = b + BitVec.ofNat 64 0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  rw [eb]
  rw [seg8' b 0 88 80 rfl (by lia), seg8' b (0 + 8) 80 72 rfl (by lia),
    seg8' b (0 + 8 + 8) 72 64 rfl (by lia), seg8' b (0 + 8 + 8 + 8) 64 56 rfl (by lia),
    seg8' b (0 + 8 + 8 + 8 + 8) 56 48 rfl (by lia), seg8' b (0 + 8 + 8 + 8 + 8 + 8) 48 40 rfl (by lia),
    seg8' b (0 + 8 + 8 + 8 + 8 + 8 + 8) 40 32 rfl (by lia),
    seg8' b (0 + 8 + 8 + 8 + 8 + 8 + 8 + 8) 32 24 rfl (by lia),
    seg8' b (0 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8) 24 16 rfl (by lia),
    seg8' b (0 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8) 16 8 rfl (by lia)]
  simp only [Nat.reduceAdd]
  have z : b + BitVec.ofNat 64 0 = b := by simp
  rw [z, sepConj_comm]
  simp only [sepConj_assoc]

/-- The same eleven cells named from `r = b + 88` down (the pushes' and the body's first stores' form). -/
theorem frameDown11 {lo r : BitVec 64} (hlo : lo.toNat + 88 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 88#64) 8 ∗ memRegion (r - 80#64) 8 ∗ memRegion (r - 72#64) 8 ∗ memRegion (r - 64#64) 8 ∗
        memRegion (r - 56#64) 8 ∗ memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 8 ∗ memRegion (r - 32#64) 8 ∗
        memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 ∗
        memRegion lo ((r - 88#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have h88 : (r - 88#64).toNat = r.toNat - 88 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e : r = r - 88#64 + 88#64 := (BitVec.sub_add_cancel r 88#64).symm
  conv => lhs; rw [e]
  rw [frameUp11 (b := r - 88#64) (by lia) (by lia)]
  have e1 : r - 88#64 + 8#64 = r - 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 88#64 + 16#64 = r - 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 88#64 + 24#64 = r - 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 88#64 + 32#64 = r - 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 88#64 + 40#64 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 88#64 + 48#64 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r - 88#64 + 56#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r - 88#64 + 64#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e9 : r - 88#64 + 72#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e10 : r - 88#64 + 80#64 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]

end ConLecheX86.Prove.F11.Dread
