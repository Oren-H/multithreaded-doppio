import ConLecheX86.F2.Compose.Supply.CtxSupply
import ConLecheX86.F2.Prove.Head.KnotLaw
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Supply.WalkRangeM
import ConLecheX86.F2.Prove.F7.DomMatchLv.DomMeets
import ConLecheX86.F2.Compose.Knot.ConstWords
import ConLecheX86.F2.Compose.Supply.InstLrHost
import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Knot.PlugIB
import ConLecheX86.F2.Compose.Knot.PlugLit
import ConLecheX86.F2.Compose.Closed.InferBodyM
import ConLecheX86.F2.Compose.Closed.InferBodyMDis
import ConLecheX86.F2.Compose.Closed.InferBodyMDis2
import ConLecheX86.F2.Compose.Supply.SuppliesM
import ConLecheX86.F2.Compose.Supply.Stage4M
import ConLecheX86.F2.Compose.Supply.Stage4MDis
import ConLecheX86.F2.Compose.Closed.C3ClosedDis
import ConLecheX86.F2.Compose.Bridge.RangeKnotWM
import ConLecheX86.F2.Compose.Bridge.Inst1MKnotM
import ConLecheX86.F2.Compose.Bridge.KeptLbvM
import ConLecheX86.F2.Prove.F7.Infer.GuardTop
import ConLecheX86.Hand.Prove.F7.DomMatch.Knot0Text
import ConLecheX86.Hand.Compose.Placed3.DomMatch
import ConLecheX86.Hand.Compose.Placed3.DomMatchGo0
import ConLecheX86.F2.Compose.Supply.KnotC3Kept
import ConLecheX86.F2.Compose.Knot.PlugIBText

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Compose.Supply (cNeed cNeed_slack)

namespace ConLecheX86.F2.Compose.Knot.PlugIBDis

/-- **Every question of the core leaves what is below its depth.** -/
theorem knotSt (L2 : ConLecheX86.Model.Lim2) (fe : ConLecheX86.Model.EnvV) (n : Nat) (e : Bool) :
    ConLecheX86.F2.Prove.F7.KnotSt (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2) fe n e) :=
  have h := ConLecheX86.F2.Prove.F11.Strict.Knot.st_knotH L2 fe (ConLecheX86.F2.Prove.Head.stBodies_Km L2 fe) n e
  ⟨h.whnfCore, h.whnf, h.infer, h.inferIO, h.defeq, h.defeqE⟩

theorem inferBodyCalleesAt_of [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views) :
    ConLecheX86.F2.Compose.Knot.PlugIB.InferBodyCalleesAt M V := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.Placed3.inf3_infer
  obtain ⟨_, hkd⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.Hand.Compose.Placed3.inf3_dom_match
  obtain ⟨_, hkd0⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.Hand.Compose.Placed3.inf3_dom_match_go0
  obtain ⟨_, hkl⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.Placed3.inf3_dom_match_lv
  have hdmLv : ConLecheX86.F2.Prove.F7.DomMatchLv.dmLvC.Meets 0 (Kraken.Labels.label! "dom_match_lv") :=
    have hkg := (ConLecheX86.Hand.Prove.F7.DomMatch.Code.code_eq_text ▸ hkd :
      XInfixAt ConLecheX86.Hand.Prove.F7.DomMatch.Code.codeG _)
    ConLecheX86.F2.Prove.F7.DomMatchLv.dom_match_lv_meets hkl
      (ConLecheX86.Hand.Prove.F7.DomMatch.Go.goC_meets_code hkg (ConLecheX86.Hand.Prove.F7.DomMatch.armsOK hkg))
  have hilp : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata],
      (ConLecheX86.F2.Prove.F7.instLPK (ConLecheX86.F2.Compose.Closed.InferBodyM.KVm M V.WL) cNeed).Meets 0
        (Kraken.Labels.label! "inst_lparams") := by
    intro _ _
    exact ConLecheX86.F2.Compose.Supply.Stage4MDis.instLPK_c3M_dis (ro := ConLecheX86.Text.Version37.rodata)
      ConLecheX86.F2.Compose.Closed.C3ClosedDis.part108Callees_closed M V.WL
  have hrr : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata],
      (ConLecheX86.F2.Prove.F7.instRevRangeK (ConLecheX86.F2.Compose.Closed.InferBodyM.KVm M V.WL)
        cNeed).Meets 0 (Kraken.Labels.label! "inst_rev_range_m") := by
    intro _ _
    exact ConLecheX86.F2.Compose.Supply.Stage4M.instRevRangeK_c3M
      (by intro Y; exact @ConLecheX86.F2.Compose.Bridge.RangeKnotWM.instRevRangeK_of_rangeCM Y) M V.WL V
  have hrc : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata],
      (ConLecheX86.F2.Prove.F7.instRevRangeCK (ConLecheX86.F2.Compose.Closed.InferBodyM.KVm M V.WL)
        4832).Meets 0 (Kraken.Labels.label! "inst_rev_range_c") := by
    intro _ _
    obtain ⟨_, hkir⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_inst_rev_m
    obtain ⟨_, hka3⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
    obtain ⟨_, hkl3⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_lam
    obtain ⟨_, hkp3⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_pi
    obtain ⟨_, hkb3⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_bvar
    obtain ⟨_, hke3⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_let
    obtain ⟨_, hkj3⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj
    obtain ⟨_, hkw3⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
    exact ConLecheX86.F2.Compose.Supply.WalkRangeM.instRevRangeC_fieldM M V hka3 hkl3 hkp3 hkb3 hke3 hkj3 hkw3 4832 hkir (by lia)
  have hin : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata],
      (ConLecheX86.F2.Prove.F7.inst1K (ConLecheX86.F2.Compose.Closed.InferBodyM.KVm M V.WL) cNeed).Meets 0
        (Kraken.Labels.label! "inst1_m") := by
    intro _ _
    exact ConLecheX86.F2.Compose.Supply.Stage4M.inst1K_c3M
      (by intro Y; exact @ConLecheX86.F2.Compose.Bridge.L18M.inst1K_of_native_plainM Y) hM V.WL V
  refine ⟨⟨ConLecheX86.F2.Compose.Supply.SuppliesM.hL_supplyM M V.WL,
    ConLecheX86.F2.Compose.Supply.SuppliesM.hmax_supplyM M V.WL,
    ConLecheX86.F2.Compose.Supply.CtxSupply.ctxFree_c3M M V.WL,
    fun n fe e => knotSt V.L2 fe n e,
    cNeed, cNeed, cNeed, cNeed, cNeed, cNeed, cNeed, ConLecheX86.F2.Compose.Supply.CtxSupply.closeNeed, cNeed, cNeed, cNeed, 4832,
    cNeed_slack, cNeed_slack, cNeed_slack, cNeed_slack, cNeed_slack, cNeed_slack, cNeed_slack, ConLecheX86.F2.Compose.Supply.CtxSupply.closeNeed_slack,
    cNeed_slack, cNeed_slack, cNeed_slack, by unfold ConLecheX86.Prove.F7.cStackSlack; lia,
    ConLecheX86.F2.Compose.Closed.InferBodyM.hms_c3M (V := V) M V.WL,
    ConLecheX86.F2.Compose.Supply.CtxSupply.ctxOpen_c3M M V.WL,
    ConLecheX86.F2.Compose.Closed.InferBodyM.hpi_c3M (V := V) M V.WL,
    ConLecheX86.F2.Compose.Closed.InferBodyM.hls_c3M (V := V) M V.WL,
    ConLecheX86.F2.Compose.Closed.InferBodyM.hli_c3M (V := V) M V.WL,
    ConLecheX86.F2.Compose.Closed.InferBodyM.hlo_c3M (V := V) M V.WL,
    ConLecheX86.F2.Compose.Closed.InferBodyM.hct_c3M (V := V) M V.WL,
    hilp,
    ConLecheX86.F2.Compose.Supply.CtxSupply.ctxClose_c3M M V.WL,
    hrr, hin,
    fun n hKM => ?_, fun n hKM => ?_,
    ConLecheX86.Hand.Prove.F7.DomMatch.domMatchGo0K_meets hkd hkd0 _,
    ConLecheX86.F2.Compose.Supply.LrSupply.instLrK_host M V.WL, hdmLv, ConLecheX86.F2.Compose.Knot.constWords_whole M V.WL, hrc⟩,
    ConLecheX86.F2.Compose.Knot.PlugLit.litTypeAt M hM V,
    ConLecheX86.F2.Compose.Supply.KnotC3Kept.inferOut_c3 M hM V⟩
  · exact ConLecheX86.F2.Compose.Closed.InferBodyM.hdarg_c3M (V := V) M V.WL
      (fun [XHost] => ConLecheX86.F2.Compose.Supply.SuppliesM.hH_supplyM M V.WL)
      (fun [XHost] => ConLecheX86.F2.Compose.Supply.SuppliesM.hL_supplyM M V.WL) n hk hKM
  · exact ConLecheX86.F2.Compose.Closed.InferBodyM.hguard_c3M (V := V) M V.WL
      (fun [XHost] => ConLecheX86.F2.Compose.Supply.SuppliesM.hH_supplyM M V.WL)
      (fun [XHost] => ConLecheX86.F2.Compose.Supply.SuppliesM.hL_supplyM M V.WL)
      (fun [XHost] => (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptLbvM M V.WL).withEnv)
      hilp
      (ConLecheX86.F2.Compose.Closed.InferBodyM.hil_c3M (V := V) M V.WL)
      (ConLecheX86.F2.Compose.Supply.CtxSupply.ctxFree_c3M M V.WL)
      (ConLecheX86.F2.Compose.Supply.CtxSupply.ctxOpen_c3M M V.WL)
      hin
      ConLecheX86.F2.Compose.Closed.InferBodyMDis.hz_c3
      ConLecheX86.F2.Compose.Closed.InferBodyMDis.hzww_c3
      ConLecheX86.F2.Compose.Closed.InferBodyMDis.hef_c3
      ConLecheX86.F2.Compose.Closed.InferBodyMDis2.hbi_c3
      ConLecheX86.F2.Compose.Closed.InferBodyMDis2.hbv_c3
      (fun hk KR KL n hKM hH hL hilp' hfsl hil hfree hco hin' hz hzww hef hbi hbv =>
        ConLecheX86.F2.Prove.F7.Infer.Guard.Top.infer_guard_meets_f2 hk
          (ConLecheX86.F2.Compose.Closed.InferBodyM.KVm M V.WL) V.Knot V.L2 KR KL n hKM hH hL
          cNeed_slack cNeed_slack cNeed_slack cNeed_slack hilp' hfsl hil hfree hco hin' hz hzww hef hbi hbv)
      n hk hKM

theorem inferBodyCalleesAt_closed [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.Knot.PlugIB.InferBodyCalleesAt M V :=
  fun M _ hM V => inferBodyCalleesAt_of M hM V

end ConLecheX86.F2.Compose.Knot.PlugIBDis
