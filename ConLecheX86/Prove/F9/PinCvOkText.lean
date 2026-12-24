import ConLecheX86.Prove.F9.PinCvOk
import ConLecheX86Text.F9A2

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F9.Pin

namespace ConLecheX86.Prove.F9.PinCv

/-- The hand-written blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F9A2.fn.pin_cv_ok := by rfl

variable [XHost]

theorem pin_cv_ok_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F9A2.fn.pin_cv_ok k)
    (hl : LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq")) :
    pinCvC.Meets 0 (Kraken.Labels.label! "pin_cv_ok") :=
  pinCv_meets_code (X86WP.infix_append_left (code_eq_text ▸ hk)) (LpsEqRW.lpsEqRW_meets hl)

end ConLecheX86.Prove.F9.PinCv
