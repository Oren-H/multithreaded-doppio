import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Bridge.PartMakerLeafM
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.Lvl.LeqFn
import ConLecheX86.F2.Prove.Lvl.LeqTop
import ConLecheX86.F2.Prove.Lvl.LeqRest1A
import ConLecheX86.F2.Prove.Lvl.LeqRest1B
import ConLecheX86.F2.Prove.Lvl.LeqRest2
import ConLecheX86.F2.Prove.Lvl.LeqImax2
import ConLecheX86.F2.Prove.Lvl.LeqImax3
import ConLecheX86.F2.Prove.Lvl.Split
import ConLecheX86.F2.Prove.Lvl.FlatMeets
import ConLecheX86.F2.Prove.Lvl.Nf.Top
import ConLecheX86.Check.Final
import ConLecheX86.F2.Prove.F11.G0.PiResult
import ConLecheX86.Prove.F11.G0.Alloc
import ConLecheX86.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.Store.MkFVarFix2
import ConLecheX86.F2.Prove.Store.MkConstFix2
import ConLecheX86.F2.Prove.Store.GenFixCuts2
import ConLecheX86.F2.Prove.Store.GenMkLit2
import ConLecheX86.F2.Prove.Store.MkLSucc2
import ConLecheX86.F2.Prove.Store.MkLMax2
import ConLecheX86.F2.Prove.Store.MkLIMax2
import ConLecheX86.F2.Prove.Store.MkLParam2
import ConLecheX86.F2.Prove.Store.MkNStr2
import ConLecheX86.F2.Prove.Store.MkNNum2
import ConLecheX86.F2.Compose.Bridge.SFitWholeM
import ConLecheX86.F2.Compose.Bridge.LeafReadersB
import ConLecheX86.F2.Compose.Supply.StepWalk
import ConLecheX86.F2.Prove.F11.Leaf.FamTele
import ConLecheX86.F2.Prove.F11.Leaf.WhnfTele
import ConLecheX86.F2.Prove.F11.Leaf.CloseTele
import ConLecheX86.F2.Compose.Bridge.LeafAbsMapM
import ConLecheX86.F2.Prove.F11.Leaf.FamTeleText
import ConLecheX86.F2.Compose.Closed.FamTeleMText
import ConLecheX86.F2.Compose.Bridge.LeafAbsMapMText
import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleText
import ConLecheX86.F2.Prove.F11.Leaf.WhnfTeleText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.FamTeleMDis

theorem famTele_of_makers_c3 {ro : Program} :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro]
      (T : ConLecheX86.F2.Prove.F11.TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat),
      112 ≤ nd →
      (ConLecheX86.F2.Prove.F7.whnfC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "whnf") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T (80 - 48)).Meets 0 (Kraken.Labels.label! "st_mk_fvar") →
      (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T (80 - 48)).Meets 0 (Kraken.Labels.label! "inst1_m") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkSortK T 80).Meets 0 (Kraken.Labels.label! "st_mk_sort") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkPiK T 112).Meets 0 (Kraken.Labels.label! "st_mk_pi") →
      (ConLecheX86.F2.Prove.F11.Leaf.absRangeK T 112).Meets 0 (Kraken.Labels.label! "abs_range") →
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
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro]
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
      (ConLecheX86.F2.Prove.F11.Leaf.mkPiK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 112).Meets 0
        (Kraken.Labels.label! "st_mk_pi") →
      (ConLecheX86.F2.Prove.F11.Leaf.absRangeK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 112).Meets 0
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
    ∀ [HostOf ConLecheX86.Text.Version37.code ro] (T : ConLecheX86.F2.Prove.F11.TierI),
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
    (fun _ _ _ {L2} M L T hV {k} hk nd hnd {kap kla kpi kbv kle kpr kwr} hap hla hpi hbv hle hpr hwr =>
      ConLecheX86.F2.Compose.Bridge.LeafAbsMapM.leafAbsRangeK_f5b1M M L T hV hk nd hnd
        hap hla hpi hbv hle hpr hwr)
    T

end ConLecheX86.F2.Compose.Closed.FamTeleMDis
