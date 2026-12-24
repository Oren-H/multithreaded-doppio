import ConLecheX86.F2.Prove.F5.InstLiftTop
import ConLecheX86.F2.Prove.F5.InstLiftCodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Exit ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.F5.InstLift

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5 ConLecheX86.Prove.F5.InstLift
variable [XHost]

theorem instLift_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.inst_lift k) {kl : Nat} (hleaf : XInfixAt ConLecheX86.F2.Prove.Walk.Whole.leafCode kl) {V : Tables2} {m dd : Nat}
    (hgo : Go.MetGo V m (dd - 64))
    (hclear : ConLecheX86.F2.Prove.Walk.Wn.Key.bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear"))
    (hold : (instLiftC V m dd).Meets (dd + 16) (Kraken.Labels.label! "inst_lift_b")) :
    (instLiftC V m dd).Meets (dd + 16) (Kraken.Labels.label! "inst_lift__door") :=
  instLift_meets_code (ConLecheX86.F2.Prove.F5.InstLiftCode.top_infix hk) hleaf hgo hclear hold

end ConLecheX86.F2.Prove.F5.InstLift
