import ConLecheX86.F2.Prove.F11.Leaf.CloseTele
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

variable [XHost]

theorem ib_close_tele_closed (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_close_tele k) (c nd : Nat) (hnd : 40 ≤ nd)
    (hc : c + 64 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (har : (ConLecheX86.F2.Prove.F11.Leaf.absRangeK T c).Meets 0 (Kraken.Labels.label! "abs_range"))
    (hpi : (ConLecheX86.F2.Prove.F11.Leaf.mkPiK T c).Meets 0 (Kraken.Labels.label! "st_mk_pi")) :
    (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T nd).Meets 0 (Kraken.Labels.label! "ib_close_tele") :=
  ConLecheX86.F2.Prove.F11.Leaf.CloseTele.ib_close_tele_meets T hk c nd hnd hc har hpi

end ConLecheX86.F2.Compose.Closed
