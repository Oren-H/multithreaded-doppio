import ConLecheX86.F2.Prove.F5c.IlpXM
import ConLecheX86.F2.Prove.F5c.LiftIlpXPlain

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)

namespace ConLecheX86.F2.Compose.Closed.NckC3MPaid

theorem instLPXK_of_native_dw : ∀ [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
    T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw →
    ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {nd : Nat}, 32 ≤ nd →
    (∀ i0, (ConLecheX86.F2.Prove.F5c.ilpC
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))).Meets 0
        (Kraken.Labels.label! "inst_lparams")) →
    (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L nd).Meets 0 (Kraken.Labels.label! "inst_lparams") := by
  intro _ M _ Lw T hTV L _ hnd hn
  exact ConLecheX86.F2.Prove.F5c.Lift.IlpX.instLPXK_of_lpsFit
    (ConLecheX86.F2.Prove.F5c.Lift.IlpXM.instLPXK_of_native_dw M Lw T hTV L hnd hn)

end ConLecheX86.F2.Compose.Closed.NckC3MPaid
