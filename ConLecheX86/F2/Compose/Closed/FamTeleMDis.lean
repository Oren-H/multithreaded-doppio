import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Closed.FamTeleM
import ConLecheX86.F2.Prove.F11.Leaf.FamTele
import ConLecheX86.F2.Prove.F11.Leaf.WhnfTele
import ConLecheX86.F2.Prove.F11.Leaf.CloseTele
import ConLecheX86.F2.Compose.Bridge.LeafAbsMapM
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.FamTeleMDis

theorem famTele_of_makers_c3 {ro : Program} :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ro]
      (T : ConLecheX86.F2.Prove.F11.TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat),
      112 ≤ nd →
      (ConLecheX86.F2.Prove.F7.whnfC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "whnf") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T (80 - 48)).Meets 0 (Kraken.Labels.label! "st_mk_fvar") →
      (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T (80 - 48)).Meets 0 (Kraken.Labels.label! "inst1_m") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkSortK T 80).Meets 0 (Kraken.Labels.label! "st_mk_sort") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkPiK T 16).Meets 0 (Kraken.Labels.label! "st_mk_pi") →
      (ConLecheX86.F2.Prove.F11.Leaf.absRangeK T 16).Meets 0 (Kraken.Labels.label! "abs_range") →
      ∀ mode : ConLeche.CheckMode,
        (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK T mode L nd).Meets 0
          (Kraken.Labels.label! "ib_family_telescope") := by
  intro _ _ T L nd
  exact ConLecheX86.F2.Compose.Closed.FamTeleM.famTele_of_makers_c3 (ro := ro)
    (fun _ T L {k} hk c nd hnd hpr hwt hms hcl =>
      ConLecheX86.F2.Prove.F11.Leaf.FamTele.ib_family_telescope_meets T L hk c nd hnd hpr hwt hms hcl)
    (fun _ T {k} hk c nd hnd hal hwh hfv hi1 =>
      ConLecheX86.F2.Prove.F11.Leaf.WhnfTele.ib_whnf_tele_meets T hk c nd hnd hal hwh hfv hi1)
    (fun _ T {k} hk c nd hnd hc har hpi =>
      ConLecheX86.F2.Prove.F11.Leaf.CloseTele.ib_close_tele_meets T hk c nd hnd hc har hpi)
    T L nd

theorem famTele_c3M {ro : Program} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (V : ConLecheX86.F2.Compose.Views) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ro]
      (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (nd : Nat),
      112 ≤ nd →
      (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K ConLecheX86.Model.knotFuel).Meets 0
          (Kraken.Labels.label! "whnf") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) (80 - 48)).Meets 0
        (Kraken.Labels.label! "st_mk_fvar") →
      (ConLecheX86.F2.Prove.F11.Leaf.inst1IK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) (80 - 48)).Meets 0
        (Kraken.Labels.label! "inst1_m") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkSortK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 80).Meets 0
        (Kraken.Labels.label! "st_mk_sort") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkPiK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 16).Meets 0
        (Kraken.Labels.label! "st_mk_pi") →
      (ConLecheX86.F2.Prove.F11.Leaf.absRangeK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 16).Meets 0
        (Kraken.Labels.label! "abs_range") →
      ∀ mode : ConLeche.CheckMode,
        (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode L nd).Meets 0
          (Kraken.Labels.label! "ib_family_telescope") := by
  intro _ _ L nd hnd hwh hfv hi1 hms hpi har
  exact famTele_of_makers_c3 (ro := ro)
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L nd hnd hwh hfv hi1 hms hpi har

theorem famTele_c3M_closed [XHost] {ro : Program} {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {Lb : Nat}
    (hM : M.Is Lb) {L2 : ConLecheX86.Model.Lim2} (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (leafMkFVarIK_of_mkFVarCM : ∀ [XHost] {L2 : ConLecheX86.Model.Lim2}
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
      (T : ConLecheX86.F2.Prove.F11.TierI), T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L →
      ∀ {entry : Int64}, ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 entry → ∀ (nd : Nat),
      (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T nd).Meets 0 entry) :
    ∀ [HostOf ConLecheX86.Text.Version14.code ro] (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw →
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat), 112 ≤ nd →
      (ConLecheX86.F2.Prove.F7.whnfC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "whnf") →
      ∀ mode : ConLeche.CheckMode,
        (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK T mode L nd).Meets 0
          (Kraken.Labels.label! "ib_family_telescope") := by
  intro _ T
  exact ConLecheX86.F2.Compose.Closed.FamTeleM.famTele_c3M_closed (ro := ro) hM Lw
    (fun _ T L {k} hk c nd hnd hpr hwt hms hcl =>
      ConLecheX86.F2.Prove.F11.Leaf.FamTele.ib_family_telescope_meets T L hk c nd hnd hpr hwt hms hcl)
    (fun _ T {k} hk c nd hnd hal hwh hfv hi1 =>
      ConLecheX86.F2.Prove.F11.Leaf.WhnfTele.ib_whnf_tele_meets T hk c nd hnd hal hwh hfv hi1)
    (fun _ T {k} hk c nd hnd hc har hpi =>
      ConLecheX86.F2.Prove.F11.Leaf.CloseTele.ib_close_tele_meets T hk c nd hnd hc har hpi)
    leafMkFVarIK_of_mkFVarCM
    (fun _ {L2} M L T hV {k} hk nd hnd {kap kla kpi kbv kle kpr kwr} hap hla hpi hbv hle hpr hwr =>
      ConLecheX86.F2.Compose.Bridge.LeafAbsMapM.leafAbsRangeK_f5b1M M L T hV hk nd hnd
        hap hla hpi hbv hle hpr hwr)
    T

end ConLecheX86.F2.Compose.Closed.FamTeleMDis
