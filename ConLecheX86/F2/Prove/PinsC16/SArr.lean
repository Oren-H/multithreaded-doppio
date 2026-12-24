import ConLecheX86.Prove.PinsC16.SArr
import ConLecheX86Text.F2
import ConLecheX86.Prove.PinsC16.SArrText

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.PinsC16.SArr

set_option maxRecDepth 8192 in
theorem tie : ConLecheX86.Text.F2.fn.pn_sarr = ConLecheX86.Text.Checker3C16.fn.pn_sarr := by rfl

theorem pn_sarr_meets [XHost] {k : Nat}
    (hstr : ConLecheX86.Prove.Pins.StrC16.pnStrC.Meets ConLecheX86.Prove.Pins.StrC16.D
      (Kraken.Labels.label! "pn_str"))
    (hk : XInfixAt ConLecheX86.Text.F2.fn.pn_sarr k) :
    ConLecheX86.Prove.PinsC16.SArr.pnSArrC.Meets (ConLecheX86.Prove.Pins.StrC16.D + 16)
      (Kraken.Labels.label! "pn_sarr") :=
  ConLecheX86.Prove.PinsC16.SArr.pn_sarr_meets hstr (tie ▸ hk)

end ConLecheX86.F2.Prove.PinsC16.SArr
