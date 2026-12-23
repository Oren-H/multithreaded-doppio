import ConLecheX86Text.Version14
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Bridge.NestOccKM
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.F2.Compose.Bridge.KeptLbvM
import ConLecheX86.F2.Compose.Bridge.LbvViewOf
import ConLecheX86.F2.Compose.F11Edges.Part207
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Prove.View.WholeM

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.Leg3UpperM

theorem g4t_hno_c3M {ro : Program}
    (nativeNestOcc_c3 : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ro],
      ConLecheX86.F2.Prove.F11.nestOccK.Meets 0 (Kraken.Labels.label! "ib_nest_occ")) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ro] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
      {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
      (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ n : Nat, 48 ≤ n →
      (ConLecheX86.F2.Prove.F11.nestOccROK T n).Meets 0 (Kraken.Labels.label! "ib_nest_occ") := by
  intro _ _ M L2 L T hV n hn
  exact ConLecheX86.F2.Compose.Bridge.NestOccKM.nestOccROK_of_nestOccKM_fit M L T hV hn nativeNestOcc_c3

theorem hhlC_c3M {ro : Program} [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.hasLooseBVarInK T nd).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in") := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_has_loose_bvar
  have Lb : ConLecheX86.F2.Prove.F5.HasLooseBVar.LbvView T.V := by
    rw [hV]
    exact ConLecheX86.F2.Compose.Bridge.Kept.lbvViewOf _
      (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M Lw)
      (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptLbvM M Lw)
  exact ConLecheX86.F2.Compose.F11Edges.Part207.hasLooseBVarInK_of_text hk T nd Lb

end ConLecheX86.F2.Compose.Closed.Leg3UpperM
