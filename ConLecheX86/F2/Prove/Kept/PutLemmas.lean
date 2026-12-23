import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.PutLemmas

open Kraken.X64

namespace ConLecheX86.F2.Prove.Kept

/-- The guard's test is the `F_NRES` bit of the header unit: the zero flag is set iff `nres` is false. -/
theorem guard_eq (us : List (BitVec 32)) (j : Nat) :
    ((us.getD j 0#32 &&& 1024#32) == 0#32) = !nres us j := by
  simp only [nres]
  generalize us.getD j 0#32 = w
  have e : (1024#32 : BitVec 32) = BitVec.twoPow 32 10 := by decide
  rw [e, BitVec.and_twoPow]
  have hb : w.getLsbD 10 = (w.toNat / 1024 % 2 == 1) := by
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
    simp only [Nat.one_and_eq_mod_two]
    rcases Nat.mod_two_eq_zero_or_one (w.toNat / 2 ^ 10) with h | h <;> simp [h]
  rw [hb]
  rcases (w.toNat / 1024 % 2 == 1)
  · simp
  · simp only [Bool.not_true]; decide

end ConLecheX86.F2.Prove.Kept
