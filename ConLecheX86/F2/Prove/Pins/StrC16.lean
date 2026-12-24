import ConLecheX86.Prove.Pins.StrC16
import ConLecheX86Text.F2
import ConLecheX86.Prove.Pins.StrC16Text

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Pins.StrC16

set_option maxRecDepth 8192 in
theorem tie : ConLecheX86.Text.F2.fn.pn_str = ConLecheX86.Text.Checker3C16.fn.pn_str := by rfl

theorem pn_str_meets [XHost] {k : Nat}
    (hps : ConLecheX86.Prove.F1.PsStrC16.psStrC.Meets 0 (Kraken.Labels.label! "ps_str"))
    (hk : XInfixAt ConLecheX86.Text.F2.fn.pn_str k) :
    ConLecheX86.Prove.Pins.StrC16.pnStrC.Meets ConLecheX86.Prove.Pins.StrC16.D (Kraken.Labels.label! "pn_str") :=
  ConLecheX86.Prove.Pins.StrC16.pn_str_meets hps (tie ▸ hk)

end ConLecheX86.F2.Prove.Pins.StrC16
