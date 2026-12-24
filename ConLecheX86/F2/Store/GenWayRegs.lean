import ConLecheX86.F2.Store.GenBehind

open ConLecheX86.Model

namespace ConLecheX86.Prove.Store

open ConLecheX86.Hand.Prove.Store.HotSeq (placeOf)

/-- The fold's step as the registers hold it. -/
theorem foldW_reg (x w : BitVec 64) :
    (w + x) * 18446744072069020081#64 ^^^ ((w + x) * 18446744072069020081#64) >>> 32 = foldW x w := by
  rw [BitVec.add_comm w x]
  rfl

theorem foldW_reg0 (x : BitVec 64) :
    x * 18446744072069020081#64 ^^^ (x * 18446744072069020081#64) >>> 32 = foldW x 0#64 := (foldW_zero x).symm

/-- The count at the call: the register of the units. -/
theorem up_start {u : Nat} {r : BitVec 64} (hr : r.toNat = u) (hu : u < 16) : r = BitVec.setWidth 64 (up u 0) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, up_toNat hu, hr]
  unfold placeOf
  omega

/-- Both additions at once, as the stepper folds them. -/
theorem up_far1 {u : Nat} (hu : u < 16) {n : Nat} (h16 : (n + 1) % 8 = 0) (hn : n + 1 < 528) :
    up u n + 536870928#32 = up u (n + 1) := by
  rw [← up_far hu h16 hn, BitVec.add_assoc]
  rfl

end ConLecheX86.Prove.Store
