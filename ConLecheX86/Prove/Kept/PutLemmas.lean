import ConLecheX86.Prove.Kept.PutView

open Kraken.X64

namespace ConLecheX86.Prove.Kept

/-- The low half of a register, from its `toNat % 2^32`. -/
theorem low32_of {r : BitVec 64} {v : Nat} (h : r.toNat % 2 ^ 32 = v) :
    BitVec.setWidth 32 r = BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

/-- `kr_fresh`'s area below a put's frame: `(rsp - 32) - 16 = rsp - 48`. -/
theorem sub32_16 (r : BitVec 64) : r - 32#64 - 16#64 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

end ConLecheX86.Prove.Kept
