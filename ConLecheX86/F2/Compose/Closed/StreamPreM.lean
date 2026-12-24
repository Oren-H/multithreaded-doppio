import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.View.HView
import ConLecheX86.F2.Compose.Bridge.B14
import ConLecheX86.F2.Compose.Bridge.B15
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Compose.Closed.StreamClosedC3
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F9.ResolveC
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamPre
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.View.HView
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.F11.StreamPreText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Compose.Closed.StreamPreM

theorem ib_stream_pre_atM {ro : Program} [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (nd : Nat) (hnd : 128 ≤ nd)
    {LK : Lim2} {K : ConLecheX86.F2.Compose.Bridge.Kept.KeptKRel LK T.V}
    (KL : ConLecheX86.F2.Compose.Bridge.Kept.KeptLbv LK T.V K)
    (hLP : (ConLecheX86.F2.Prove.F9.Resolve.allLPDN T 96).Meets 0
      (Kraken.Labels.label! "all_lparams_defined"))
    (hCR : (ConLecheX86.F2.Prove.F9.Resolve.constsResolveDC T 32).Meets 0
      (Kraken.Labels.label! "consts_resolve"))
    (hUR : (ConLecheX86.F2.Prove.F9.Resolve.unresDC T 96).Meets 0
      (Kraken.Labels.label! "unres_class")) :
    (ConLecheX86.F2.Prove.F11.streamPreIC T nd).Meets 0
      (Kraken.Labels.label! "ib_stream_pre") := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Stream1_ib_rec_ty_check
  have hSorry : ∀ fe x σ, ConLecheX86.F2.Prove.F7.KRep T.V fe x σ →
      ConLecheX86.Prove.F9.Uc.SorryLive σ.store fe.wk := by
    rw [hV]
    exact fun _ _ _ h => ConLecheX86.F2.Prove.View.sorryLive_of_hOKW h.1 h.2.2.2.1
  exact ConLecheX86.F2.Prove.F11.StreamPre.ib_stream_pre_meets T hk nd 32 96 32 96
    (ConLecheX86.F2.Compose.Closed.StreamClosedC3.ib_stream_closed_closed_c3 (ro := ro) T KL 32 (by omega))
    (ConLecheX86.F2.Compose.Bridge.B14.allLPK_of_allLPDN hLP)
    (ConLecheX86.F2.Compose.Bridge.B15.constsResolveK_of_constsResolveDC hCR (Nat.le_refl 32))
    hUR
    ⟨by omega, by omega, by omega, by omega⟩ hSorry

theorem ib_stream_pre_tierOfM {ro : Program} [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) (nd : Nat) (hnd : 128 ≤ nd)
    {LK : Lim2} {K : ConLecheX86.F2.Compose.Bridge.Kept.KeptKRel LK (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V}
    (KL : ConLecheX86.F2.Compose.Bridge.Kept.KeptLbv LK (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V K)
    (hLP : (ConLecheX86.F2.Prove.F9.Resolve.allLPDN (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 96).Meets 0
      (Kraken.Labels.label! "all_lparams_defined"))
    (hCR : (ConLecheX86.F2.Prove.F9.Resolve.constsResolveDC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 32).Meets 0
      (Kraken.Labels.label! "consts_resolve"))
    (hUR : (ConLecheX86.F2.Prove.F9.Resolve.unresDC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 96).Meets 0
      (Kraken.Labels.label! "unres_class")) :
    (ConLecheX86.F2.Prove.F11.streamPreIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
      (Kraken.Labels.label! "ib_stream_pre") :=
  ib_stream_pre_atM (ro := ro) M V (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
    (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL) nd hnd KL hLP hCR hUR

end ConLecheX86.F2.Compose.Closed.StreamPreM
