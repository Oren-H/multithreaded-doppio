import ConLecheX86.Hand.Compose.Stage4MX
import ConLecheX86.Hand.Lx.LiftX2M

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost)

namespace ConLecheX86.F2.Compose.Supply.Stage4MXDis

theorem instLPXK_c3M_dis [XHost]
    (ilpx_native : ∀ i0 : ConLecheX86.Prove.Store.StoreTImg, (ConLecheX86.Hand.Lx.ilpXC
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))).Meets 0
        (Kraken.Labels.label! "inst_lparams_x"))
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {nd : Nat} (hnd : 48 ≤ nd) :
    (ConLecheX86.F2.Prove.F7.LxK.instLPXK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0
      (Kraken.Labels.label! "inst_lparams_x") :=
  ConLecheX86.F2.Compose.Supply.Stage4MX.instLPXK_c3M
    (fun [_inst : XHost] M {L2} L {nd} hnd hn =>
      ConLecheX86.F2.Prove.F5c.Lift.IlpM.LX2M.ilpXK_of_native_dw (L2 := L2) (nd := nd) M L hnd hn)
    ilpx_native M L hnd

end ConLecheX86.F2.Compose.Supply.Stage4MXDis
