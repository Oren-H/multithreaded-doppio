import ConLecheX86Text.Version29
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Closed.has_loose_bvar_in
import ConLecheX86.F2.Prove.F5.HasLooseBVarKF11
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F11.KCallees

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F11 (TierI)

namespace ConLecheX86.F2.Compose.Supply.PartRulesOf

variable [XHost]

theorem hasLooseBVarInK_placed {code ro : Program} [HostOf code ro]
    (P_has_loose_bvar : ConLecheX86.Text.F2.fn.has_loose_bvar <:+: code)
    (T : TierI) (nd : Nat)
    (Lb : ConLecheX86.F2.Prove.F5.HasLooseBVar.LbvView T.V) :
    (ConLecheX86.F2.Prove.F11.hasLooseBVarInK T nd).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in") :=
  ConLecheX86.F2.Prove.F5.HasLooseBVarF11.hasLooseBVarInK_of_readC T Lb
    (ConLecheX86.F2.Compose.Closed.has_loose_bvar_in_closed (ro := ro) P_has_loose_bvar)

end ConLecheX86.F2.Compose.Supply.PartRulesOf
