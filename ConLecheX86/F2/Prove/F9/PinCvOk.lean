import ConLecheX86.Prove.F9.PinCvOk
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.Prove.F9.PinCvOkText

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F9.PinCv

variable [XHost]

theorem text_eq : ConLecheX86.Text.F2.fn.pin_cv_ok = ConLecheX86.Text.F9A2.fn.pin_cv_ok :=
  ConLecheX86.F2.Tie.Checker5_pin_cv_ok_f2.trans ConLecheX86.Compose.CutTieC3.F9A2_pin_cv_ok_c3

theorem pin_cv_ok_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.pin_cv_ok k)
    (hl : ConLecheX86.Prove.F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq")) :
    ConLecheX86.Prove.F9.PinCv.pinCvC.Meets 0 (Kraken.Labels.label! "pin_cv_ok") :=
  ConLecheX86.Prove.F9.PinCv.pin_cv_ok_meets (text_eq ▸ hk) hl

end ConLecheX86.F2.Prove.F9.PinCv
