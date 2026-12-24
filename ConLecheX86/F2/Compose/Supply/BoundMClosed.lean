import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Supply.BoundM
import ConLecheX86.F2.Compose.Closed.ib_flags_at
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.BoundMClosed

variable [XHost]

theorem h_bound_atM {ro : Program} [HostOf ConLecheX86.Text.Version26.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (f_ib_check_ctors : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_ctors k →
      ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
      (ConLecheX86.F2.Prove.F11.G2.ctorsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "ib_check_ctors")) :
    ∀ nB : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nB →
      (ConLecheX86.F2.Prove.F11.G2.Bound.boundEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
        ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nB).Meets 0 (Kraken.Labels.label! "ib_check_bound") :=
  ConLecheX86.F2.Compose.Supply.BoundM.h_bound_atM (ro := ro)
    (fun T _ hk nd => ConLecheX86.F2.Compose.Closed.ib_flags_at_closed T hk nd) M V f_ib_check_ctors

end ConLecheX86.F2.Compose.Supply.BoundMClosed
