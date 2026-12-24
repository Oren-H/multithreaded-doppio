import ConLecheX86Text.Version37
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
import ConLecheX86.F2.Compose.Bridge.FamMakersM
import ConLecheX86.F2.Compose.Closed.ib_pi_result
import ConLecheX86.F2.Compose.Closed.st_mk_sort
import ConLecheX86.F2.Compose.Closed.PartCallees
import ConLecheX86.F2.Compose.Closed.st_mk_pi
import ConLecheX86.F2.Compose.Supply.ZeroWordsText
import ConLecheX86.F2.Compose.Values.F2C3

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.FamTeleM

theorem famTele_of_makers_c3 {ro : Program}
    (ib_family_telescope_meets : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)
      (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_family_telescope k → ∀ (c nd : Nat), 32 + c ≤ nd →
      (@ConLecheX86.F2.Prove.F11.G0.piResultC _ ConLecheX86.Model.RState T.I).Meets 0
        (Kraken.Labels.label! "ib_pi_result") →
      (ConLecheX86.F2.Prove.F11.Leaf.whnfTeleK T c).Meets 0 (Kraken.Labels.label! "ib_whnf_tele") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkSortK T c).Meets 0 (Kraken.Labels.label! "st_mk_sort") →
      (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T c).Meets 0 (Kraken.Labels.label! "ib_close_tele") →
      ∀ mode : ConLeche.CheckMode,
        (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK T mode L nd).Meets 0
          (Kraken.Labels.label! "ib_family_telescope"))
    (ib_whnf_tele_meets : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.ib_whnf_tele k → ∀ (c nd : Nat), 48 + c ≤ nd →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      (ConLecheX86.F2.Prove.F7.whnfC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "whnf") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T c).Meets 0 (Kraken.Labels.label! "st_mk_fvar") →
      (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m") →
      (ConLecheX86.F2.Prove.F11.Leaf.whnfTeleK T nd).Meets 0 (Kraken.Labels.label! "ib_whnf_tele"))
    (ib_close_tele_meets : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_close_tele k → ∀ (c nd : Nat), 40 ≤ nd →
      c + 64 ≤ ConLecheX86.Prove.F7.cStackSlack →
      (ConLecheX86.F2.Prove.F11.Leaf.absRangeK T c).Meets 0 (Kraken.Labels.label! "abs_range") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkPiK T c).Meets 0 (Kraken.Labels.label! "st_mk_pi") →
      (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T nd).Meets 0 (Kraken.Labels.label! "ib_close_tele")) :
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
  intro _ _ T L nd hnd hwh hfv hi1 hms hpi har
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Fam1_ib_family_telescope
  obtain ⟨_, h_wt⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Leaf1_ib_whnf_tele
  obtain ⟨_, h_cl⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Leaf1_ib_close_tele
  exact ib_family_telescope_meets T L hk 80 nd (by lia)
    (@ConLecheX86.F2.Compose.Closed.ib_pi_result_closed _ ConLecheX86.Text.Version37.code ro _
      ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_strip_pis ConLecheX86.Model.RState T.I)
    (ib_whnf_tele_meets T h_wt (80 - 48) 80 (by lia)
      (ConLecheX86.F2.Compose.Closed.PartCallees.ib_alloc_closed_c3 (ro := ro)) hwh hfv hi1)
    hms
    (ib_close_tele_meets T h_cl 112 80 (by lia) (by simp only [ConLecheX86.Prove.F7.cStackSlack]; lia)
      har hpi)

theorem famTele_c3M_closed [XHost] {ro : Program} {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {Lb : Nat}
    (hM : M.Is Lb) {L2 : ConLecheX86.Model.Lim2} (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (ib_family_telescope_meets : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)
      (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_family_telescope k → ∀ (c nd : Nat), 32 + c ≤ nd →
      (@ConLecheX86.F2.Prove.F11.G0.piResultC _ ConLecheX86.Model.RState T.I).Meets 0
        (Kraken.Labels.label! "ib_pi_result") →
      (ConLecheX86.F2.Prove.F11.Leaf.whnfTeleK T c).Meets 0 (Kraken.Labels.label! "ib_whnf_tele") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkSortK T c).Meets 0 (Kraken.Labels.label! "st_mk_sort") →
      (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T c).Meets 0 (Kraken.Labels.label! "ib_close_tele") →
      ∀ mode : ConLeche.CheckMode,
        (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK T mode L nd).Meets 0
          (Kraken.Labels.label! "ib_family_telescope"))
    (ib_whnf_tele_meets : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.ib_whnf_tele k → ∀ (c nd : Nat), 48 + c ≤ nd →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      (ConLecheX86.F2.Prove.F7.whnfC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "whnf") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T c).Meets 0 (Kraken.Labels.label! "st_mk_fvar") →
      (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m") →
      (ConLecheX86.F2.Prove.F11.Leaf.whnfTeleK T nd).Meets 0 (Kraken.Labels.label! "ib_whnf_tele"))
    (ib_close_tele_meets : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_close_tele k → ∀ (c nd : Nat), 40 ≤ nd →
      c + 64 ≤ ConLecheX86.Prove.F7.cStackSlack →
      (ConLecheX86.F2.Prove.F11.Leaf.absRangeK T c).Meets 0 (Kraken.Labels.label! "abs_range") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkPiK T c).Meets 0 (Kraken.Labels.label! "st_mk_pi") →
      (ConLecheX86.F2.Prove.F11.Leaf.closeTeleG T nd).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (leafMkFVarIK_of_mkFVarCM : ∀ [XHost] {L2 : ConLecheX86.Model.Lim2}
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
      (T : ConLecheX86.F2.Prove.F11.TierI), T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L →
      ∀ {entry : Int64}, ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 entry → ∀ (nd : Nat),
      (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T nd).Meets 0 entry)
    (leafAbsRangeK_f5b1M : ∀ [XHost] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] {L2 : ConLecheX86.Model.Lim2}
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
      (T : ConLecheX86.F2.Prove.F11.TierI), T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L →
      ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.abs_range k → ∀ (nd : Nat), 112 ≤ nd →
      ∀ {kap kla kpi kbv kle kpr kwr : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app kap → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kla →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kpi → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kbv →
      XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let kle → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kpr →
      XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kwr →
      (ConLecheX86.F2.Prove.F11.Leaf.absRangeK T nd).Meets 0 (Kraken.Labels.label! "abs_range")) :
    ∀ [HostOf ConLecheX86.Text.Version37.code ro] (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw →
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat), 112 ≤ nd →
      (ConLecheX86.F2.Prove.F7.whnfC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "whnf") →
      ∀ mode : ConLeche.CheckMode,
        (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK T mode L nd).Meets 0
          (Kraken.Labels.label! "ib_family_telescope") := by
  intro _ T hV L nd hnd hwh
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨_, h_ms⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_sort
  obtain ⟨_, h_fv⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_fvar
  obtain ⟨_, h_app⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
  obtain ⟨_, h_bvar⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_bvar
  obtain ⟨_, h_lam⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_lam
  obtain ⟨_, h_pi⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_pi
  obtain ⟨_, h_let⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_let
  obtain ⟨_, h_proj⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj
  obtain ⟨_, h_wrap⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  obtain ⟨_, h_ar⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_abs_range
  obtain ⟨_, h_ir⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  exact famTele_of_makers_c3 (ro := ro) ib_family_telescope_meets ib_whnf_tele_meets ib_close_tele_meets
    T L nd hnd hwh
    (leafMkFVarIK_of_mkFVarCM M Lw T hV
      (ConLecheX86.F2.Compose.Values.F2C3.st_mk_fvar_c3 (ro := ro) h_fv) (80 - 48))
    (ConLecheX86.F2.Compose.Bridge.FamMakersM.inst1_supplyM
      hM Lw T hV (c := 80 - 48) (by lia) h_app h_bvar h_lam h_pi h_let h_proj h_wrap h_ir)
    (ConLecheX86.F2.Compose.Bridge.MakerKnot.MLM.leafMkSortK_of_mkSortCM M Lw T hV
      (ConLecheX86.F2.Compose.Closed.st_mk_sort_closed (ro := ro)
        ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_gen_fix h_ms) 80)
    (ConLecheX86.F2.Compose.Bridge.LeafMakersA.MLM.leafMkPiK_of_mkPiCM M Lw T hV
      (ConLecheX86.F2.Compose.Closed.st_mk_pi_closed h_pi) 112)
    (leafAbsRangeK_f5b1M M Lw T hV h_ar 112 (by lia) h_app h_lam h_pi h_bvar h_let h_proj h_wrap)

end ConLecheX86.F2.Compose.Closed.FamTeleM
