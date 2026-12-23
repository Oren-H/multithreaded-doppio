import X86WP.Rules.Int2

open Kraken.X64

namespace ConLecheX86.Pilot

/-- `adcq %r11, %rax` with `r11 = y`, `rax = x`: the word. -/
theorem adc_val (y x : BitVec 64) (c : Bool) :
    y + x + BitVec.ofNat 64 c.toNat = BitVec.ofNat 64 (x.toNat + y.toNat + c.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : c.toNat < 2 ^ 64 := by cases c <;> decide
  omega

/-- `adcq %r11, %rax` with `r11 = y`, `rax = x`: the carry out. -/
theorem adc_cf (y x : BitVec 64) (c : Bool) :
    (X86WP.Flags.adc (w := .W64) y x c).cf = decide (2 ^ 64 ≤ x.toNat + y.toNat + c.toNat) := by
  simp only [X86WP.Flags.adc, StatusFlags.from_result, BitVec.unsigned]
  have ha := x.isLt; have hb := y.isLt
  have hc : c.toNat ≤ 1 := by cases c <;> decide
  have e : (y + x + BitVec.ofNat 64 c.toNat).toNat = (x.toNat + y.toNat + c.toNat) % 2 ^ 64 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  show ((((y + x + BitVec.ofNat 64 c.toNat).toNat : Nat) : Int) != (y.toNat : Int) + (x.toNat : Int) + (c.toNat : Int)) = _
  rw [e]
  by_cases h : 2 ^ 64 ≤ x.toNat + y.toNat + c.toNat
  · simp only [h, decide_true, bne_iff_ne, ne_eq]; omega
  · simp only [h, decide_false, bne_eq_false_iff_eq]; omega

end ConLecheX86.Pilot
