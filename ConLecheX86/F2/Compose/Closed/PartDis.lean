import ConLecheX86.F2.Compose.Closed.Part292
import ConLecheX86.F2.Prove.F11.Iota.FlagsAtMeets

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed.Part292

variable [XHost]

theorem ib_flags_at_closed_dis (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_flags_at k) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.G2.flagsAtG T ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0
      (Kraken.Labels.label! "ib_flags_at") :=
  ib_flags_at_closed (fun T nd hk => ConLecheX86.F2.Prove.F11.Iota.FlagsAt.flagsAtG_meets_checker2 T nd hk)
    T hk nd

end ConLecheX86.F2.Compose.Closed.Part292
