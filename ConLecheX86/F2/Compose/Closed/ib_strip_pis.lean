import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.G0.Strip
import ConLecheX86.F2.Prove.F11.G0.StripText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

variable [XHost]

theorem ib_strip_pis_closed (σ : Type) [ConLecheX86.Model.Ind.IndCtx σ] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_strip_pis k) :
    (ConLecheX86.F2.Prove.F11.G0.stripPisC σ).Meets 0 (Kraken.Labels.label! "ib_strip_pis") :=
  ConLecheX86.F2.Prove.F11.G0.Strip.ib_strip_pis_meets σ hk

end ConLecheX86.F2.Compose.Closed
