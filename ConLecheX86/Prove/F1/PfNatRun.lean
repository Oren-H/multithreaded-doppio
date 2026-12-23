import ConLecheX86.Prove.F1.PfNat
import ConLecheX86.Prove.F1.PsNatRun

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.F1.PfNat

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Swar
open ConLecheX86.Prove.F1.PsNat (Cut Frame LongRegs NoDigitRegs ZeroRegs TestRegs dist entry_n ctz32 ctz7 NatRes
  isD_ne_lf isD_ne_minus isDigit_of not_isDigit_of parse_pos parse_negzero val_lt val_succ first_nd digits_le_lf
  isD_of_ult not_isD_of_ult digit_val step_val)

variable [XHost]

omit [XHost] in
theorem low8_eq_minus_iff {bs : List (BitVec 8)} (h8 : 8 ≤ bs.length) :
    BitVec.setWidth 8 (xw bs) = 29#8 ↔ bs[0]'(by omega) = 0x2D#8 := by
  have key : BitVec.setWidth 8 (xw bs) = bs[0]'(by omega) ^^^ 0x30#8 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, xw_toNat h8]
    match bs, h8 with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, _ =>
      simp only [dl, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, hor,
        List.getElem_cons_zero, Nat.reducePow]
      have := (b0 ^^^ 0x30#8).isLt
      omega
  rw [key]
  have e : ∀ b : BitVec 8, (b ^^^ 0x30#8 = 29#8 ↔ b = 0x2D#8) := by decide
  exact e _

/-! ## The regions -/

end ConLecheX86.Prove.F1.PfNat
