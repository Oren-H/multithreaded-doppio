import ConLecheX86.F2.Store.WordsAt2

open Kraken.X64

open X86WP X86WP.Heap ConLecheX86.Prove.Store

namespace ConLecheX86.Hand.F2.Prove.Kept.ResMark

/-- The bits of three bytes, the third with what lies above it. -/
theorem bit_sum (lo b hi i : Nat) (h1 : lo < 2 ^ 8) (h2 : b < 2 ^ 8) :
    (lo + b * 2 ^ 8 + hi * 2 ^ 16).testBit i = if i < 8 then lo.testBit i else if i < 16 then b.testBit (i - 8) else hi.testBit (i - 16) := by
  have e : lo + b * 2 ^ 8 + hi * 2 ^ 16 = 2 ^ 8 * (2 ^ 8 * hi + b) + lo := by omega
  rw [e, Nat.testBit_two_pow_mul_add _ h1]
  by_cases h : i < 8
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    rw [Nat.testBit_two_pow_mul_add _ h2]
    by_cases h' : i < 16
    · rw [ite_eq_left (by omega), ite_eq_left h']
    · rw [ite_eq_right (by omega), ite_eq_right h', show i - 8 - 8 = i - 16 by omega]

/-- A byte store of the second byte with its third bit taken out leaves the unit without its bit 10. -/
theorem putU_mark (y : BitVec 32) : putU y 1 .W8 ((y >>> 8).setWidth 8 &&& 251#8) = y &&& ~~~1024#32 := by
  have h251 : ∀ i : Fin 8, (251#8).getLsbD i.1 = !decide (i.1 = 2) := by decide
  have h1024 : ∀ i : Fin 32, (1024#32).getLsbD i.1 = decide (i.1 = 10) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hb : ((y >>> 8).setWidth 8 &&& 251#8).toNat < 2 ^ 8 := BitVec.isLt _
  rw [← BitVec.testBit_toNat, toNat_putU _ _ _ _ (by decide)]
  show (y.toNat % 2 ^ 8 + ((y >>> 8).setWidth 8 &&& 251#8).toNat * 2 ^ 8 + y.toNat / 2 ^ 16 * 2 ^ 16).testBit i = _
  rw [bit_sum _ _ _ _ (Nat.mod_lt _ (by decide)) hb, BitVec.getLsbD_and, BitVec.getLsbD_not, h1024 ⟨i, hi⟩, decide_eq_true hi, Bool.true_and]
  by_cases h8 : i < 8
  · rw [ite_eq_left h8, Nat.testBit_mod_two_pow, decide_eq_true h8, Bool.true_and, decide_eq_false (by omega : ¬ i = 10), Bool.not_false, Bool.and_true, BitVec.testBit_toNat]
  · rw [ite_eq_right h8]
    by_cases h16 : i < 16
    · have h251' := h251 ⟨i - 8, by omega⟩
      simp only at h251'
      rw [ite_eq_left h16, BitVec.testBit_toNat, BitVec.getLsbD_and, h251', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, decide_eq_true (by omega : i - 8 < 8), Bool.true_and,
        show 8 + (i - 8) = i by omega]
      by_cases h10 : i = 10
      · subst h10; rfl
      · rw [decide_eq_false h10, decide_eq_false (by omega : ¬ i - 8 = 2)]
    · rw [ite_eq_right h16, Nat.testBit_div_two_pow, show i - 16 + 16 = i by omega, decide_eq_false (by omega : ¬ i = 10), Bool.not_false, Bool.and_true, BitVec.testBit_toNat]

end ConLecheX86.Hand.F2.Prove.Kept.ResMark
