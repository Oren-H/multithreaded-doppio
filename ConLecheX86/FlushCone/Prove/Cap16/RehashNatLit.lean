import ConLecheX86.FlushCone.Prove.Cap16.RehashW3Key

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Cap16

variable [XHost]

omit [XHost] in
/-- Bit 11 of a number, as a mask. -/
theorem and2048 (s : Nat) : s &&& 2048 = s / 2 ^ 11 % 2 ^ 1 * 2 ^ 11 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (2048 : Nat) = (2 ^ 1 - 1) * 2 ^ 11 by decide]
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : 11 ≤ i
  · rw [show i - 11 + 11 = i by omega]
    simp only [h, decide_true, Bool.true_and]
    exact Bool.and_comm ..
  · simp [h]

omit [XHost] in
/-- **What `testl $2048, %eax` reads is header bit 11** (`fld w 11 1`, the F_BIGNAT bit): the test is on the
low 32 bits, and bit 11 is one of them. -/
theorem test2048_fld {w : BitVec 64} :
    (BitVec.setWidth 32 w &&& 2048#32 = 0#32) ↔ fld w 11 1 = 0 := by
  have hb : (BitVec.setWidth 32 w &&& 2048#32).toNat = w.toNat % 2 ^ 32 &&& 2048 := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth]
    rfl
  constructor
  · intro h
    have h0 : w.toNat % 2 ^ 32 &&& 2048 = 0 := by rw [← hb, h]; rfl
    rw [and2048] at h0
    simp only [Store.fld]
    omega
  · intro h
    simp only [Store.fld] at h
    apply BitVec.eq_of_toNat_eq
    rw [hb, and2048, BitVec.toNat_ofNat]
    omega

omit [XHost] in
/-- A SMALL literal: bit 11 clear means a value below `2 ^ 64`, which is a fixed node of three words whose
third key word is empty. -/
theorem natlit_small {w : BitVec 64} {v : Node} (h9 : tagOf v = 9) (hnb : NatBitOK w v)
    (hbit : fld w 11 1 = 0) : genFixed v = true ∧ genW3 v = 0#64 ∧ v.words = 3 := by
  cases v with
  | e e =>
    cases e <;>
      first
        | (simp only [tagOf] at h9 <;> omega)
        | (rename_i n
           simp only [NatBitOK] at hnb
           have hlt : n < 2 ^ 64 := by
             have hns : ¬ (2 ^ 64 ≤ n) := by rw [← hnb, hbit]; decide
             omega
           exact ⟨by simp [genFixed, hlt], rfl, by simp [Node.words, hlt]⟩)
  | l l => cases l <;> simp only [tagOf] at h9 <;> omega
  | ls us => simp only [tagOf] at h9; omega
  | n n => cases n <;> simp only [tagOf] at h9 <;> omega
  | s y => simp only [tagOf] at h9; omega
  | bs y => simp only [tagOf] at h9; omega

omit [XHost] in
/-- A BIG literal: bit 11 set means a chunk, whose key part starts three words into the node. -/
theorem natlit_var {w : BitVec 64} {v : Node} (h9 : tagOf v = 9) (hnb : NatBitOK w v)
    (hbit : fld w 11 1 = 1) : genVar v = true ∧ genOff v = 3 := by
  cases v with
  | e e =>
    cases e <;>
      first
        | (simp only [tagOf] at h9 <;> omega)
        | (rename_i n
           simp only [NatBitOK] at hnb
           have hge : 2 ^ 64 ≤ n := by rw [← hnb]; exact hbit
           exact ⟨by simp [genVar, hge], rfl⟩)
  | l l => cases l <;> simp only [tagOf] at h9 <;> omega
  | ls us => simp only [tagOf] at h9; omega
  | n n => cases n <;> simp only [tagOf] at h9 <;> omega
  | s y => simp only [tagOf] at h9; omega
  | bs y => simp only [tagOf] at h9; omega

end ConLecheX86.Prove.Cap16
