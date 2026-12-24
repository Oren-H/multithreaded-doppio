import ConLecheX86.F2.Prove.F5.InstLiftBTop

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Exit ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.F5.InstLiftB

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5 ConLecheX86.Prove.F5.InstLift
variable [XHost]

theorem instLift_meets {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftBCode.code k) {V : Tables2} {m dd : Nat}
    (hgo : (instLiftGoC V m dd).Meets dd (Kraken.Labels.label! "inst_lift_go_b"))
    (hwrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    (instLiftC V m dd).Meets (dd + 16) (Kraken.Labels.label! "inst_lift_b") :=
  instLift_meets_code (ConLecheX86.F2.Prove.F5.InstLiftBCode.top_infix hk) hgo hwrap

end ConLecheX86.F2.Prove.F5.InstLiftB
