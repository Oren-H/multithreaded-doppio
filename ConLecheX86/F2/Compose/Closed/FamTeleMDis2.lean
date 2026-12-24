import ConLecheX86Text.Version30
import ConLecheX86.F2.Compose.Closed.FamTeleMDis
import ConLecheX86.F2.Compose.Closed.ClassReadM

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.FamTeleMDis2

/-- **`famTele_c3M_closed` with no hypothesis left**. -/
theorem famTele_c3M_closed [XHost] {ro : Program} {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {Lb : Nat}
    (hM : M.Is Lb) {L2 : ConLecheX86.Model.Lim2} (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ∀ [HostOf ConLecheX86.Text.Version30.code ro] (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw →
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat), 112 ≤ nd →
      (ConLecheX86.F2.Prove.F7.whnfC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "whnf") →
      ∀ mode : ConLeche.CheckMode,
        (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK T mode L nd).Meets 0
          (Kraken.Labels.label! "ib_family_telescope") :=
  ConLecheX86.F2.Compose.Closed.FamTeleMDis.famTele_c3M_closed (ro := ro) hM Lw
    (fun inst {L2'} M' L' T' hV' {entry} h nd' =>
      @ConLecheX86.F2.Compose.Bridge.MakerKnot.PartRM.leafMkFVarIK_of_mkFVarCM inst M' L2' L' T' hV' entry h nd')

end ConLecheX86.F2.Compose.Closed.FamTeleMDis2
