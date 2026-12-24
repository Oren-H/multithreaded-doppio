import ConLecheX86Text.Version30
import ConLecheX86.F2.Compose.Supply.Stage4M
import ConLecheX86.F2.Prove.F5c.IlpM

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Mech
open X86WP (XHost)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Compose.Supply (cNeed)

namespace ConLecheX86.F2.Compose.Supply.Stage4MDis

theorem instLPK_c3M_dis {ro : Program}
    (H : ConLecheX86.F2.Compose.Closed.PartC3.Callees)
    [XHost] [HostOf ConLecheX86.Text.Version30.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    (ConLecheX86.F2.Prove.F7.instLPK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) cNeed).Meets 0
      (Kraken.Labels.label! "inst_lparams") :=
  ConLecheX86.F2.Compose.Supply.Stage4M.instLPK_c3M (ro := ro)
    (fun [_inst : XHost] M {L2} L {nd} hnd hn =>
      ConLecheX86.F2.Prove.F5c.Lift.IlpM.ilpKW_of_native_dw (L2 := L2) (nd := nd) M L hnd hn) H M L

end ConLecheX86.F2.Compose.Supply.Stage4MDis
