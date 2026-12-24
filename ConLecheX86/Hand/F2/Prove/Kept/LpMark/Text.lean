import ConLecheX86Text.Version29
import ConLecheX86.Hand.F2.Prove.Kept.LpMark.Meets

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.Hand.F2.Prove.Kept.LpMark

set_option maxRecDepth 8192 in
/-- The blocks are the text of `lp_mark.s`. -/
theorem code_eq_text : ConLecheX86.Text.Version29.fn.lp_mark = code := by rfl

variable [XHost]

/-- **`lp_mark` meets its contract** at every placement of the text of `lp_mark.s`. -/
theorem lp_mark_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.lp_mark k) (ans : Handle → Option Bool) : (lpMarkC ans).Meets 0 (Kraken.Labels.label! "lp_mark") := by
  rw [code_eq_text] at hk
  exact lp_mark_meets_code hk ans

end ConLecheX86.Hand.F2.Prove.Kept.LpMark
