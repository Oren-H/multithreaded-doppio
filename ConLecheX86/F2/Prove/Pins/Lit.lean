import ConLecheX86.Prove.Pins.Lit
import ConLecheX86Text.F2
import ConLecheX86.Prove.Pins.LitText

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Pins.Lit

set_option maxRecDepth 8192 in
theorem tie : ConLecheX86.Text.F2.fn.pn_lit = ConLecheX86.Text.Pins1b.fn.pn_lit := by rfl

theorem pn_lit_meets [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.pn_lit k) :
    ConLecheX86.Prove.Pins.Lit.litC.Meets 0 (Kraken.Labels.label! "pn_lit") :=
  ConLecheX86.Prove.Pins.Lit.pn_lit_meets (tie ▸ hk)

end ConLecheX86.F2.Prove.Pins.Lit
