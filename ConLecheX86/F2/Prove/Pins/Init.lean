import ConLecheX86.Prove.Pins.Init
import ConLecheX86Text.F2
import ConLecheX86.Prove.Pins.InitText

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Pins.Init

set_option maxRecDepth 8192 in
theorem tie : ConLecheX86.Text.F2.fn.pn_init = ConLecheX86.Text.Pins1b.fn.pn_init := by rfl

theorem pn_init_meets [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.pn_init k) :
    ConLecheX86.Prove.Pins.Init.initC.Meets 0 (Kraken.Labels.label! "pn_init") :=
  ConLecheX86.Prove.Pins.Init.pn_init_meets (tie ▸ hk)

end ConLecheX86.F2.Prove.Pins.Init
