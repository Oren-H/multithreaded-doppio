import ConLecheX86.Hand.Prove.F1.PsLinesPredict
import ConLecheX86.Hand.Prove.F1.PsLinesCarry

open Kraken.X64

open X86WP.Heap

namespace ConLecheX86.Hand.Prove.F1.PsLinesPred627

open ConLecheX86.Prove.F1 (bytesU)
open ConLecheX86.Hand.Prove.F1.PsLinesPredict (digits8 enc8 enc8_low enc8_succ enc8_of_bytes bytes_of_enc8)
open ConLecheX86.Hand.Prove.F1.PsLinesCarry (carryW carryW_enc8_succ enc8_top)

/-- A prediction: `r12 = w`, eight digits, and `r13 = enc8 w`. -/
def PredW (r12 r13 : BitVec 64) : Prop :=
  ∃ w, 10 ^ 7 < w ∧ w < 10 ^ 8 ∧ r12 = BitVec.ofNat 64 w ∧ r13 = enc8 w

/-- The prediction registers: none (`r12` negative and `r13`'s low byte `0`) or a prediction. -/
def Pred (r12 r13 : BitVec 64) : Prop :=
  (r12.msb = true ∧ BitVec.setWidth 8 r13 = 48#8) ∨ PredW r12 r13

end ConLecheX86.Hand.Prove.F1.PsLinesPred627
