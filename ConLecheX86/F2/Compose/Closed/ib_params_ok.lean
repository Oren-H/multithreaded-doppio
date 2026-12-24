import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Prove.F11.Iota.ParamsOkIForm
import ConLecheX86.F2.Prove.F11.Iota.ParamsOkITop
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.Iota.ParamsOkITopText

open Kraken.X64

open X86WP X86WP.Mech ConLecheX86.Check
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

variable [XHost]

theorem ib_params_ok_closed {code ro : Program} [ConLecheX86.Compose.HostOf code ro]
    (T : ConLecheX86.F2.Prove.F11.TierI) :
    ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_params_ok k →
      ∀ nd : Nat, (ConLecheX86.F2.Prove.F11.Iota.ParamsOkI.paramsOkIC32 T nd).Meets 0
        (Kraken.Labels.label! "ib_params_ok") :=
  fun hk nd => ConLecheX86.F2.Prove.F11.Iota.ParamsOkI.ib_params_ok_meets T hk nd

end ConLecheX86.F2.Compose.Closed
