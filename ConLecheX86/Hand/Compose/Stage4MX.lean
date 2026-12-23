import ConLecheX86.Hand.Lx.KIlpX
import ConLecheX86.Hand.Lx.Contracts
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.WTg

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost)

namespace ConLecheX86.F2.Compose.Supply.Stage4MX

/-- **`hilp` at the map's whole view for `inst_lparams_x`**: the knot form at every need `nd ≥ 48`, from the native meets
through the map's lift. -/
theorem instLPXK_c3M
    (ilpXK_of_native_dw_M : ∀ [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
      (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {nd : Nat}, 48 ≤ nd →
      (∀ i0, (ConLecheX86.Hand.Lx.ilpXC
        (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))).Meets 0
          (Kraken.Labels.label! "inst_lparams_x")) →
      (ConLecheX86.F2.Prove.F7.LxK.instLPXK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0
        (Kraken.Labels.label! "inst_lparams_x"))
    [XHost]
    (ilpx_native : ∀ i0 : ConLecheX86.Prove.Store.StoreTImg, (ConLecheX86.Hand.Lx.ilpXC
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))).Meets 0
        (Kraken.Labels.label! "inst_lparams_x"))
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {nd : Nat} (hnd : 48 ≤ nd) :
    (ConLecheX86.F2.Prove.F7.LxK.instLPXK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0
      (Kraken.Labels.label! "inst_lparams_x") :=
  ilpXK_of_native_dw_M M L hnd ilpx_native

end ConLecheX86.F2.Compose.Supply.Stage4MX
