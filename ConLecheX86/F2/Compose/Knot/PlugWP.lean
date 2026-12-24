import ConLecheX86.F2.Compose.Bridge.AsksSeenBy
import ConLecheX86.F2.Compose.Supply.KnotC3Kept
import ConLecheX86.F2.Compose.Supply.KnotC3Wc
import ConLecheX86.F2.Compose.Supply.InstLrHost
import ConLecheX86.F2.Compose.Knot.PlugRP
import ConLecheX86.F2.Prove.Head.Proj
import ConLecheX86.Hand.Prove.Kept.AsksSeen
import ConLecheX86.F2.Prove.Head.WmTie
import ConLecheX86.F2.Prove.Head.NameWhole
import ConLecheX86.F2.Compose.Bridge.KeptSeen
import ConLecheX86.F2.Compose.Bridge.KeptSeenBy
import ConLecheX86.F2.Compose.F8
import ConLecheX86.Hand.Prove.F7.ProjLazy
import ConLecheX86Text.Version37
import ConLecheX86.Hand.Prove.Kept.XSeen
import ConLecheX86.Hand.Prove.Kept.XSeenBy
import ConLecheX86.F2.Compose.F7Edges.F7Edges10
import ConLecheX86.F2.Compose.F7Edges.F7Edges10ConstInstM
import ConLecheX86.F2.Compose.F7Edges.F7Edges10UnfoldDefM
import ConLecheX86.F2.Compose.Supply.CtCalleesC3Dis
import ConLecheX86.Hand.Compose.CtCalleesXC3Dis
import ConLecheX86.F2.Prove.F7.AsksUse
import ConLecheX86.F2.Compose.Supply.AsksWhole

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Knot.PlugWP

/-- The read-only data. -/
abbrev RO : Program := ConLecheX86.Text.Version37.rodata

/-- **`wm_proj` at one map and views.** -/
theorem wmProjAt_of [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) (hlit : ConLecheX86.F2.Compose.Knot.PlugRP.ProjLeavesAt M V)
    (hrun : ConLecheX86.F2.Compose.Supply.KnotC3.WmRunAt M V) : ConLecheX86.F2.Compose.Supply.KnotC3.WmProjAt M V := by
  obtain ⟨nw, hnw, hrunM⟩ := hrun
  obtain ⟨nd, hnd, hlp⟩ := hlit
  obtain ⟨_, p_wm⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_wm_run
  obtain ⟨_, p_rp⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_reduce_proj
  obtain ⟨_, p_ef⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_env_find
  obtain ⟨_, p_sl⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3l_F5_Spine_code_len
  obtain ⟨_, p_sf⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3l_F5_Spine_code_fill
  obtain ⟨_, p_xg⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_x_get
  obtain ⟨_, p_cv⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_const_val_at
  obtain ⟨_, p_xp⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_x_put
  obtain ⟨_, p_kf⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_fresh
  obtain ⟨_, p_rw⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_res_walk
  obtain ⟨_, p_app⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, p_lam⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, p_pi⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, p_bv⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, p_let⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, p_prj⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, p_ww⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  obtain ⟨_, p_ir⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  have h_irr : (ConLecheX86.F2.Prove.F7.instRevRangeK
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) 65536).Meets 0
      (Kraken.Labels.label! "inst_rev_range_m") :=
    ConLecheX86.F2.Compose.Supply.KnotC3Wc.RangeMap.instRevRangeK_of_rangeCM M V.WL
      (fun st0 i0 dd => ConLecheX86.F2.Compose.Supply.StepWalk.rangeM_wk p_ir p_app p_lam p_pi p_bv p_let p_prj
        p_ww i0 st0 dd)
      65536 (by lia) ConLecheX86.F2.Compose.Supply.StepWalk.dm16_slack
  have h_sl := ConLecheX86.F2.Prove.F5.Spine.spine_len_meets p_sl
  have h_sf := ConLecheX86.F2.Prove.F5.Spine.spine_fill_meets p_sf
  have h_ef := ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets p_ef
  have h_fx := ConLecheX86.F2.Compose.F8.f8_far_x (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.F8.kr_far_in3
  have h_xg : (ConLecheX86.F2.Prove.F7.Whnf.getC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (fun fe e => ConLecheX86.Model.probeU fe e .whnf) 72).Meets 0 (Kraken.Labels.label! "kr_x_get") :=
    ConLecheX86.F2.Compose.F7Edges10.whnf_getC_of_xGetK
      (ConLecheX86.F2.Compose.Bridge.Kept.xGetK_meets p_xg h_fx ConLecheX86.F2.Compose.F8.xGetMore_c3
        (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL)
        (ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M V.WL) (Nat.le_refl 72))
  have h_pw : (ConLecheX86.F2.Prove.F7.Whnf.putC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (fun fe e => ConLecheX86.Model.putUMF2 V.L2 fe e .whnf) 72).Meets 0 (Kraken.Labels.label! "kr_x_put") :=
    ConLecheX86.F2.Compose.F7Edges10.whnf_putC_of_xPutK
      (ConLecheX86.F2.Compose.Bridge.Kept.xPutK_meets p_xp p_kf p_rw ConLecheX86.F2.Compose.Supply.KnotC3Kept.lmPut48_c3 h_fx
        (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL)
        (ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M V.WL)
        (ConLecheX86.F2.Compose.Bridge.PutLawsWM.putLawsWholeM M V.WL) (Nat.le_refl 72))
  have h_cv : (ConLecheX86.F2.Prove.F5c.constValAtK
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))).Meets 0
      (Kraken.Labels.label! "const_val_at") :=
    ConLecheX86.F2.Compose.F7Edges10.constValAtK_of_allF5M (ro := RO)
      (ConLecheX86.F2.Compose.Supply.CtCalleesC3Dis.allF5_of_c3_holds RO V) M
      (fun i0 => ConLecheX86.Hand.Compose.CtCalleesXC3Dis.ctCalleesX_c3_closed V i0) p_cv
  have h_ci : (ConLecheX86.Hand.Prove.F7.ConstInst.constInstAtK
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))).Meets 0
      (Kraken.Labels.label! "const_inst_at") :=
    ConLecheX86.F2.Compose.F7Edges10.constInstAtK_of_placed M
      (fun i0 => ConLecheX86.Hand.Compose.CtCalleesXC3Dis.ctCalleesX_c3_closed V i0) p_cv
  obtain ⟨_, p_as⟩ := ConLecheX86.F2.Compose.Supply.AsksSupply.at_seen
  obtain ⟨_, p_asb⟩ := ConLecheX86.F2.Compose.Supply.AsksSupply.at_seenBy
  have h_as := ConLecheX86.F2.Compose.Bridge.Kept.asksSeenK_of_meets (ConLecheX86.F2.Prove.View.WholeM.wholeStk M V.WL) (ConLecheX86.F2.Compose.Bridge.Kept.wholeAskUpM M V.WL) (ns := 88) (by lia)
    (ConLecheX86.Hand.Prove.Kept.AsksSeen.asks_seen_meets p_as h_fx)
  have h_asb := ConLecheX86.F2.Compose.Bridge.Kept.asksSeenByK_of_meets (ConLecheX86.F2.Prove.View.WholeM.wholeStk M V.WL) (ConLecheX86.F2.Compose.Bridge.Kept.wholeAskUpM M V.WL) (ns := 88) (by lia)
    (ConLecheX86.F2.Prove.F7.AsksSeenBy.asks_seen_by_meets p_asb h_fx)
  rw [← ConLecheX86.F2.Prove.Head.WmCode.code_eq_text] at p_wm
  obtain ⟨_, p_wp⟩ := ConLecheX86.F2.Prove.Head.proj_at p_wm
  intro f hb
  have h_rp := ConLecheX86.F2.Prove.F7.ReduceProj.reduce_proj_meets (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
    (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) p_rp f hnd hlp h_ef
  have h_pl := ConLecheX86.Hand.Prove.F7.ProjLazy.proj_lazy_meets
    (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) V.L2 p_rp 0 f
    (by unfold ConLecheX86.Prove.F7.cStackSlack; lia) (by unfold ConLecheX86.Prove.F7.cStackSlack; lia)
    ConLecheX86.F2.Compose.Supply.KnotC3Wc.room_ok
    (by unfold ConLecheX86.Prove.F7.cStackSlack; lia) (by unfold ConLecheX86.Prove.F7.cStackSlack; lia)
    (ConLecheX86.F2.Prove.F7.ReduceNat.ViewFlagsM.rnView_of_whole M V.WL)
    h_sl h_ef h_xg h_as h_pw (ConLecheX86.F2.Compose.Supply.AsksSupply.constVal_of (ConLecheX86.F2.Prove.View.WholeM.wholeStk M V.WL) h_cv) (ConLecheX86.F2.Compose.Supply.AsksSupply.constInst_of (ConLecheX86.F2.Prove.View.WholeM.wholeStk M V.WL) h_ci) (ConLecheX86.Hand.Prove.F7.CvHit.cvT9_wholeM M V.WL)
    (ConLecheX86.F2.Compose.BridgeF7.whnfCore_rp_of_rp (nr := 0) h_rp) h_sf (ConLecheX86.F2.Compose.Supply.AsksWhole.rangeMc_of M V.WL 65536 h_irr)
    (ConLecheX86.F2.Compose.Supply.AsksSupply.instLr_of (ConLecheX86.F2.Prove.View.WholeM.wholeStk M V.WL) (ConLecheX86.F2.Compose.Supply.LrSupply.instLrK_host M V.WL))
  exact ConLecheX86.F2.Prove.Head.wm_proj_meets V.L2 (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2)
    ConLecheX86.F2.Prove.Head.wmF p_wp (Nat.le_refl f) (fun h => ConLecheX86.Hand.Prove.F7.CvHit.cvT9_wholeM M V.WL h)
    { get := h_xg, put := h_pw, lazy := h_pl, seen := h_asb, whnf := (hb f (Nat.lt_succ_self f)).whnf, field := h_rp,
      ngL := by unfold ConLecheX86.Prove.F7.cStackSlack; lia
      npuL := by unfold ConLecheX86.Prove.F7.cStackSlack; lia
      nplL := by unfold ConLecheX86.Prove.F7.cStackSlack; lia
      nsL := by unfold ConLecheX86.Prove.F7.cStackSlack; lia
      nrL := hnw
      lr_ := fun _ _ _ => rfl } (hrunM f hb) 0

/-- **`wm_proj` at every map**, relative to `lit_proj` and `wm_run`. -/
theorem wmProjAt [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (hlit : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.Knot.PlugRP.ProjLeavesAt M V)
    (hrun : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.Supply.KnotC3.WmRunAt M V) :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.Supply.KnotC3.WmProjAt M V :=
  fun M _ hM V => wmProjAt_of M V (hlit M hM V) (hrun M hM V)

end ConLecheX86.F2.Compose.Knot.PlugWP
