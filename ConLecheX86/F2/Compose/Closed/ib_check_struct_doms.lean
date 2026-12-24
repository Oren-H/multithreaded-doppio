import ConLecheX86.F2.Prove.F11.Leaf.StructDoms
import ConLecheX86Text.F2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.Leaf.StructDomsText

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F11
open ConLecheX86.Prove.F7 hiding KAcc KArgs KAt KCells KGeom KImg KRep KView rmC
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Closed

theorem ib_check_struct_doms_closed [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_struct_doms k) (nd : Nat) (hnd : 48 ≤ nd)
    (hdq : (ConLecheX86.F2.Prove.F7.defeqC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "defeq")) :
    (ConLecheX86.F2.Prove.F11.Leaf.structDomsG T nd).Meets 0 (Kraken.Labels.label! "ib_check_struct_doms") :=
  ConLecheX86.F2.Prove.F11.Leaf.StructDoms.ib_check_struct_doms_meets T hk nd hnd hdq

end ConLecheX86.F2.Compose.Closed
