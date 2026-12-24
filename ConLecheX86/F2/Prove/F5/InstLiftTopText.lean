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

theorem instLift_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.inst_lift k) {V : Tables2} {m dd : Nat}
    (hgo : (instLiftGoC V m dd).Meets dd (Kraken.Labels.label! "inst_lift_go"))
    (hwrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    (instLiftC V m dd).Meets (dd + 16) (Kraken.Labels.label! "inst_lift") :=
  instLift_meets_code (ConLecheX86.F2.Prove.F5.InstLiftCode.top_infix hk) hgo hwrap

end ConLecheX86.F2.Prove.F5.InstLift
