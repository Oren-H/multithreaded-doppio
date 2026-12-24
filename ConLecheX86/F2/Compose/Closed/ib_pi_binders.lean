import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.G0.PiBinders
import ConLecheX86.F2.Prove.F11.G0.PiBindersText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

variable [XHost]

theorem ib_pi_binders_closed {σ : Type} [ConLecheX86.Model.Ind.IndCtx σ] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_pi_binders k) :
    (ConLecheX86.F2.Prove.F11.G0.piBindersC σ).Meets 0 (Kraken.Labels.label! "ib_pi_binders") := by
  exact ConLecheX86.F2.Prove.F11.G0.PiBinders.ib_pi_binders_meets hk

end ConLecheX86.F2.Compose.Closed
