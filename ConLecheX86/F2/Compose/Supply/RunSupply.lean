import ConLecheX86.F2.Compose.Bridge.AsksSeenBy
import ConLecheX86.F2.Compose.Supply.AsksWhole
import ConLecheX86.F2.Prove.F7.AsksUse
import ConLecheX86.F2.Compose.F8
import ConLecheX86.F2.Compose.Supply.LrSupplyAll
import ConLecheX86.F2.Compose.Supply.LrSupplyHost
import ConLecheX86.F2.Compose.Supply.LrSupplyWalk
import ConLecheX86.F2.Compose.Supply.InstLrHost
import ConLecheX86.F2.Compose.Supply.ForceSupplyHost
import ConLecheX86.F2.Compose.Supply.KnotC3IotaFlat
import ConLecheX86.F2.Compose.Supply.KnotC3IotaRanked
import ConLecheX86.F2.Compose.Supply.KnotC3Maps
import ConLecheX86.F2.Compose.Supply.CtCalleesC3Dis
import ConLecheX86.Hand.Compose.CtCalleesXC3Dis
import ConLecheX86.F2.Compose.F7Edges.F7Edges10
import ConLecheX86.F2.Compose.F7Edges.F7Edges10ConstInstM
import ConLecheX86.F2.Compose.F7Edges.F7Edges10UnfoldDefM
import ConLecheX86.F2.Prove.F7.ReduceProjMain
import ConLecheX86.F2.Compose.Bridge.Kept
import ConLecheX86.F2.Compose.Bridge.KeptSeen
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.F2.Compose.Bridge.PutLawsWM
import ConLecheX86.F2.Prove.View.Laws.InstancesM
import ConLecheX86.F2.Prove.Kept.LmGet
import ConLecheX86.F2.Prove.Kept.LmPut
import ConLecheX86.F2.Prove.F7.RnViewM
import ConLecheX86.F2.Compose.BridgeF7
import ConLecheX86.Hand.Prove.F7.ProjLazy
import ConLecheX86Text.Version30
import ConLecheX86.Hand.Prove.Kept.XSeen
import ConLecheX86.Hand.Prove.Kept.XSeenBy
import ConLecheX86.F2.Compose.Closed.ReduceNatOutC3MDis5
import ConLecheX86.F2.Compose.Bridge.KeptSeenBy
import ConLecheX86.F2.Compose.Knot.PlugLit
import ConLecheX86.F2.Prove.F7.InstLrLink
import ConLecheX86.F2.Prove.F7.ReduceNatTwo
import ConLecheX86.F2.Prove.Head.CalleesOK
import ConLecheX86.F2.Compose.Bridge.XGetQ
import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.Head.LvLift
import ConLecheX86.F2.Prove.Head.NameWhole
import ConLecheX86.F2.Prove.Head.Proj
import ConLecheX86.Hand.Prove.Kept.AsksSeen
import ConLecheX86.F2.Prove.Head.Regs
import ConLecheX86.F2.Prove.Head.WmIota
import ConLecheX86.F2.Prove.View.StkWhole
import ConLecheX86.F2.Prove.Head.WmIotaText
import ConLecheX86.F2.Prove.F7.ReduceNatTwoText
import ConLecheX86.F2.Compose.Supply.KnotC3IotaFlatText
import ConLecheX86.F2.Prove.F7.IotaRecText

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Model ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (cStackSlack)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View (WholeLaws)
open ConLecheX86.F2.Prove.View.WholeM (wholeKView wholeStk)
open ConLecheX86.F2.Prove.F7.InstLr (lrH lrOK_lrH)
open ConLecheX86.F2.Prove.Head
open ConLecheX86.F2.Compose.Bridge.RangeTabK (wmW)

namespace ConLecheX86.F2.Compose.Supply.RunSupply

local notation "CODE" => ConLecheX86.Text.Version30.code
local notation "RO" => ConLecheX86.Text.Version30.rodata

variable [XHost] [HostOf CODE RO] (M : LMap) {Lb : Nat} (hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views)

/-! ## The routines without a rank -/

/-- `const_val_at` at the whole view. -/
theorem cval_whole : (ConLecheX86.F2.Prove.F5c.constValAtK (KView.withEnv (wholeKView M V.WL))).Meets 0 (Kraken.Labels.label! "const_val_at") := by
  obtain ⟨_, p_cv⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_const_val_at
  exact ConLecheX86.F2.Compose.F7Edges10.constValAtK_of_allF5M (ro := RO)
    (ConLecheX86.F2.Compose.Supply.CtCalleesC3Dis.allF5_of_c3_holds RO V) M
    (fun i0 => ConLecheX86.Hand.Compose.CtCalleesXC3Dis.ctCalleesX_c3_closed V i0) p_cv

/-- `const_inst_at` at the whole view. -/
theorem cinst_whole : (ConLecheX86.Hand.Prove.F7.ConstInst.constInstAtK (KView.withEnv (wholeKView M V.WL))).Meets 0 (Kraken.Labels.label! "const_inst_at") := by
  obtain ⟨_, p_cv⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_const_val_at
  exact ConLecheX86.F2.Compose.F7Edges10.constInstAtK_of_placed M
    (fun i0 => ConLecheX86.Hand.Compose.CtCalleesXC3Dis.ctCalleesX_c3_closed V i0) p_cv

/-- **What the unfolding of a constant asks.** -/
theorem unf_whole : UnfoldOK (wholeStk M V.WL) wmF (wmW M V.WL) where
  name := fun hr => ⟨(name_whole M V.WL hr).1, (name_whole M V.WL hr).2.1, fun _ _ c v hn => ((name_whole M V.WL hr).2.2 c v hn).2⟩
  kept := fun h _ _ _ hv => kept_whole M V.WL h hv
  raw := fun _ _ _ _ => rfl
  gen := fun _ _ => ⟨rfl, rfl⟩
  val := AsksSupply.constVal_of (wholeStk M V.WL) (cval_whole M V)

theorem lv_whole (n : Nat) (e : Bool) :
    (lvC (KView.withEnv (wholeKView M V.WL)) (fun fe => (wmF fe e (KnotWc.Km V.L2 fe n e)).lv) n).Meets 0 (Kraken.Labels.label! "asks_wm_lv") :=
  AsksWhole.lv_of M V.WL wmLvHF2 n fun _ h => lv_of_native_dw M V.WL n (LrSupply.lv_dwB (LrSupply.places_of_host (ro := RO)) h)

theorem seen_whole (n : Nat) : (seenK (wholeKView M V.WL) (KnotWc.Km V.L2) wmF 88 n).Meets 0 (Kraken.Labels.label! "asks_seen_by") := by
  obtain ⟨_, p_as⟩ := AsksSupply.at_seenBy
  exact ConLecheX86.F2.Compose.Bridge.Kept.asksSeenByK_of_meets (wholeStk M V.WL) (ConLecheX86.F2.Compose.Bridge.Kept.wholeAskUpM M V.WL) (by decide)
    (ConLecheX86.F2.Prove.F7.AsksSeenBy.asks_seen_by_meets p_as (ConLecheX86.F2.Compose.F8.f8_far_x (ro := RO) ConLecheX86.F2.Compose.F8.kr_far_in3))

/-! ## The routines at a rank below which the knot meets its contracts -/

section Ranked
variable {n : Nat} (hb : KnotBelow (KView.withEnv (wholeKView M V.WL)) (KnotWc.Km V.L2) (n + 1))
include hM hb

/-- **`iota_rec`** at the rank. -/
theorem iotaRec_whole : (iotaRecC (wholeKView M V.WL) (KnotWc.Km V.L2) n).Meets 0 (Kraken.Labels.label! "iota_rec") := by
  obtain ⟨_, hi⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_iota_rec
  obtain ⟨_, he⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_env_find
  obtain ⟨_, hs⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_spine
  obtain ⟨nd, hnd, hct, hilp, hirr, his, hls, hrba, hml⟩ := ConLecheX86.F2.Compose.Supply.KnotC3IotaFlat.iotaFlat_c3_all M hM V
  obtain ⟨hdl, hica, hicf, hiio, hle, hpm⟩ := ConLecheX86.F2.Compose.Supply.KnotC3IotaRanked.iotaRanked_c3 M hM V n hb
  exact ConLecheX86.F2.Prove.F7.IotaRec.iota_rec_meets (wholeKView M V.WL) (KnotWc.Km V.L2) hi n nd hnd hct hdl
    (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets he) hilp hirr his hica hicf hiio hle hls hpm hrba
    (ConLecheX86.F2.Prove.F5.Spine.spine_fill_meets_f2 hs) (ConLecheX86.F2.Prove.F5.Spine.spine_len_meets_f2 hs) hml

/-- **`wm_iota`** at the rank. -/
theorem iota_whole : (ConLecheX86.F2.Prove.F7.WmIota.wmIotaC (wholeKView M V.WL) (KnotWc.Km V.L2) n).Meets 0 (Kraken.Labels.label! "wm_iota") := by
  obtain ⟨_, p⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_wm_iota
  obtain ⟨nd, hnd, -, -, -, -, -, hrba, -⟩ := ConLecheX86.F2.Compose.Supply.KnotC3IotaFlat.iotaFlat_c3_all M hM V
  obtain ⟨hr, hmtc, hwh, hlm⟩ := ConLecheX86.F2.Compose.Supply.KnotC3IotaRanked.iotaRanked_major_c3 M hM V n hb
  exact ConLecheX86.F2.Prove.F7.WmIota.wm_iota_meets (wholeKView M V.WL) (KnotWc.Km V.L2) (wholeStk M V.WL) p n nd hnd
    (fun hr => ⟨(name_whole M V.WL hr).1, (name_whole M V.WL hr).2.1⟩) hr.2.2.2.2.2 hmtc hwh hlm hrba

/-- **`reduce_nat2`** at the rank. -/
theorem nat2_whole : (Loop.natTwoC (KView.withEnv (wholeKView M V.WL)) (KnotWc.Km V.L2) 0 n).Meets 0 (Kraken.Labels.label! "reduce_nat2") := by
  obtain ⟨_, p⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_reduce_nat
  obtain ⟨hRn, nd, hnd, -, -, hbin, hmk⟩ := ConLecheX86.F2.Compose.ReduceNatC3MDis5.reduceNatOut_c3M_dis5 M hM V
  exact ReduceNat.reduce_nat2_meets_text (wholeKView M V.WL) (KnotWc.Km V.L2) 0 p hRn nd hnd hbin hmk n hb

omit hb in
/-- **`reduce_proj`**, at every rank. -/
theorem field_whole (m : Nat) : (rpC (KView.withEnv (wholeKView M V.WL)) (KnotWc.Km V.L2) m).Meets 0 (Kraken.Labels.label! "reduce_proj") := by
  obtain ⟨_, hr⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_reduce_proj
  obtain ⟨_, he⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_env_find
  obtain ⟨nd, hnd, hlp⟩ := ConLecheX86.F2.Compose.Knot.PlugLit.litProjAt M hM V
  exact ConLecheX86.F2.Prove.F7.ReduceProj.reduce_proj_meets (wholeKView M V.WL) (KnotWc.Km V.L2) hr m hnd hlp
    (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets he)

end Ranked

/-- `lm_put` at its place, with the room that the puts ask. -/
theorem lmPut_place : ConLecheX86.Prove.Kept.LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put") := by
  obtain ⟨_, h⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_lm_put
  exact X86WP.Mech.Contract.Meets.mono_room (ConLecheX86.F2.Prove.Kept.LmPut.lm_put_meets_f2 h) (Nat.zero_le _) (by lia)

/-- `kr_x_get` at the memo of weak head normal forms. -/
theorem xget_whole : (Whnf.getC (KView.withEnv (wholeKView M V.WL)) (fun fe e => probeU fe e .whnf) 72).Meets 0 (Kraken.Labels.label! "kr_x_get") := by
  obtain ⟨_, p_xg⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_x_get
  exact ConLecheX86.F2.Compose.F7Edges10.whnf_getC_of_xGetK
    (ConLecheX86.F2.Compose.Bridge.Kept.xGetK_meets p_xg (ConLecheX86.F2.Compose.F8.f8_far_x (ro := RO) ConLecheX86.F2.Compose.F8.kr_far_in3) ConLecheX86.F2.Compose.F8.xGetMore_c3
      (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL) (ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M V.WL) (Nat.le_refl 72))

/-- `kr_x_get` there as a constant at the head asks it: the state, the image and the units are unchanged. -/
theorem xgetQ_whole : (getQC (KView.withEnv (wholeKView M V.WL)) (fun fe e => probeU fe e .whnf) 72).Meets 0 (Kraken.Labels.label! "kr_x_get") := by
  obtain ⟨_, p_xg⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_x_get
  exact ConLecheX86.F2.Compose.Bridge.Kept.getQC_meets p_xg (ConLecheX86.F2.Compose.F8.f8_far_x (ro := RO) ConLecheX86.F2.Compose.F8.kr_far_in3) ConLecheX86.F2.Compose.F8.xGetMore_c3
    (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL) (ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M V.WL) (Nat.le_refl 72)

theorem asksGet_whole : (asksGetK (KView.withEnv (wholeKView M V.WL)) (wmW M V.WL) 88).Meets 0 (Kraken.Labels.label! "asks_get") := by
  obtain ⟨_, p_ag⟩ := AsksSupply.at_get
  exact ConLecheX86.F2.Prove.F7.Asks.asks_get_meets (wholeStk M V.WL) p_ag (by decide) (by unfold cStackSlack; decide) (wmW M V.WL) (fun _ _ => ⟨rfl, rfl⟩) (xgetQ_whole M V)

/-- `kr_x_put` at the memo of weak head normal forms. -/
theorem xput_whole :
    (Whnf.putC (KView.withEnv (wholeKView M V.WL)) (fun fe e => putUMF2 V.L2 fe e .whnf) 72).Meets 0 (Kraken.Labels.label! "kr_x_put") := by
  obtain ⟨_, p_xp⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_x_put
  obtain ⟨_, p_kf⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_fresh
  obtain ⟨_, p_rw⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_res_walk
  exact ConLecheX86.F2.Compose.F7Edges10.whnf_putC_of_xPutK
    (ConLecheX86.F2.Compose.Bridge.Kept.xPutK_meets p_xp p_kf p_rw lmPut_place (ConLecheX86.F2.Compose.F8.f8_far_x (ro := RO) ConLecheX86.F2.Compose.F8.kr_far_in3)
      (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL) (ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M V.WL)
      (ConLecheX86.F2.Compose.Bridge.PutLawsWM.putLawsWholeM M V.WL) (Nat.le_refl 72))

/-- `inst_rev_range_m` in the plain knot form. -/
theorem range_whole : (instRevRangeK (KView.withEnv (wholeKView M V.WL)) 65536).Meets 0 (Kraken.Labels.label! "inst_rev_range_m") := by
  obtain ⟨_, p_app⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, p_lam⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, p_pi⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, p_bv⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, p_let⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, p_prj⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, p_ww⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  obtain ⟨_, p_ir⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  exact ConLecheX86.F2.Compose.Supply.KnotC3Wc.RangeMap.instRevRangeK_of_rangeCM M V.WL
    (fun st0 i0 dd => ConLecheX86.F2.Compose.Supply.StepWalk.rangeM_wk p_ir p_app p_lam p_pi p_bv p_let p_prj p_ww i0 st0 dd)
    65536 (by lia) ConLecheX86.F2.Compose.Supply.StepWalk.dm16_slack

/-- **The value kept at a constant's node**, as the machine's regions ask it. -/
theorem kvLaw_whole : Pj.KvLaw (wholeKView M V.WL) := ConLecheX86.Hand.Prove.F7.CvHit.cvT9_wholeM M V.WL

include hM in
/-- **`proj_lazy`**, at every rank. -/
theorem lazy_whole (m : Nat) :
    (ConLecheX86.Hand.Prove.F7.ProjLazy.plC (wholeKView M V.WL) (KnotWc.Km V.L2) V.L2 0 m).Meets 0 (Kraken.Labels.label! "proj_lazy") := by
  obtain ⟨_, p_rp⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_reduce_proj
  obtain ⟨_, p_ef⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_env_find
  obtain ⟨_, p_s⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_spine
  obtain ⟨_, p_as⟩ := AsksSupply.at_seen
  exact ConLecheX86.Hand.Prove.F7.ProjLazy.proj_lazy_meets (wholeKView M V.WL) (KnotWc.Km V.L2) V.L2 p_rp 0 m
    (ng := 72) (nr := 0) (nrr := 65536) (ns := 88) (np := 72)
    (by unfold cStackSlack; lia) (by unfold cStackSlack; lia) (by unfold cStackSlack; lia) (by unfold cStackSlack; lia)
    (by unfold cStackSlack; lia) (ReduceNat.ViewFlagsM.rnView_of_whole M V.WL)
    (ConLecheX86.F2.Prove.F5.Spine.spine_len_meets_f2 p_s) (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets p_ef) (xget_whole M V)
    (ConLecheX86.F2.Compose.Bridge.Kept.asksSeenK_of_meets (wholeStk M V.WL) (ConLecheX86.F2.Compose.Bridge.Kept.wholeAskUpM M V.WL) (by decide)
      (ConLecheX86.Hand.Prove.Kept.AsksSeen.asks_seen_meets p_as (ConLecheX86.F2.Compose.F8.f8_far_x (ro := RO) ConLecheX86.F2.Compose.F8.kr_far_in3)))
    (xput_whole M V) (AsksSupply.constVal_of (wholeStk M V.WL) (cval_whole M V)) (AsksSupply.constInst_of (wholeStk M V.WL) (cinst_whole M V)) (ConLecheX86.Hand.Prove.F7.CvHit.cvT9_wholeM M V.WL)
    (ConLecheX86.F2.Compose.BridgeF7.whnfCore_rp_of_rp (field_whole M hM V m)) (ConLecheX86.F2.Prove.F5.Spine.spine_fill_meets_f2 p_s) (AsksWhole.rangeMc_of M V.WL 65536 (range_whole M V))
    (AsksSupply.instLr_of (wholeStk M V.WL) (ConLecheX86.F2.Compose.Supply.LrSupply.instLrK_host M V.WL))

include hM in
/-- **What `wm_proj` calls**, at the bound `m` and the knot's rank `n`; `nr` bytes below `rsp` for `wm_run`. -/
theorem pjCallees_whole {n : Nat} (hb : KnotBelow (KView.withEnv (wholeKView M V.WL)) (KnotWc.Km V.L2) (n + 1)) (m : Nat) {nr : Nat}
    (hnr : nr + 48 ≤ cStackSlack) : PjCallees V.L2 (wholeKView M V.WL) (KnotWc.Km V.L2) wmF 72 72 0 88 nr n m where
  get := xget_whole M V
  put := xput_whole M V
  lazy := lazy_whole M hM V m
  seen := seen_whole M V n
  whnf := (hb n (Nat.lt_succ_self n)).whnf
  field := field_whole M hM V m
  ngL := by unfold cStackSlack; lia
  npuL := by unfold cStackSlack; lia
  nplL := by unfold cStackSlack; lia
  nsL := by unfold cStackSlack; lia
  nrL := hnr
  lr_ := fun _ _ _ => rfl

include hM in
theorem one_whole {n : Nat} (hb : KnotBelow (KView.withEnv (wholeKView M V.WL)) (KnotWc.Km V.L2) (n + 1))
    (hK : ∀ fe e, ConLecheX86.Prove.F11.ExtKeep.Knot.KnotKeepsX (KnotWc.Km V.L2 fe n e)) (y : KArgs (KView.withEnv (wholeKView M V.WL)) RunA) :
    Callees (wholeKView M V.WL) (KnotWc.Km V.L2) wmF lrH (wmW M V.WL) n y :=
  callees_ok (lrOK_lrH y.fe) (kvLaw_whole M V) (fun m => (ForceSupply.force_host M V.WL m).1) (nat2_whole M hM V hb) (iota_whole M hM V hb)
    (iotaRec_whole M hM V hb) (asksGet_whole M V)

end ConLecheX86.F2.Compose.Supply.RunSupply
