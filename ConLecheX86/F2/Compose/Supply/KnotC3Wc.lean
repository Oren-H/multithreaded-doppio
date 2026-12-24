import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Supply.KnotC3
import ConLecheX86.F2.Compose.Supply.KnotC3Maps
import ConLecheX86.F2.Compose.Supply.HeadWhole
import ConLecheX86.F2.Compose.Bridge.KeptTblB
import ConLecheX86.F2.Compose.Bridge.KeptWcore
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.F2.Prove.View.Laws.InstancesM
import ConLecheX86.F2.Compose.Bridge.PutLawsWM
import ConLecheX86.F2.Compose.F8
import ConLecheX86.F2.Prove.F5.MkAppNK
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Compose.Placed3.Labels6
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.F7.KnotWc
import ConLecheX86.F2.Compose.Supply.StepWalk
import ConLecheX86.F2.Compose.Bridge.RangeKnotW
import ConLecheX86.F2.Compose.Bridge.Inst1MKnot
import ConLecheX86.F2.Compose.Bridge.Inst1Knot
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.View.SFitM
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.Compose.Bridge.Inst1MKnot
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.WhnfCore
import ConLecheX86.F2.Prove.Head.Slot14
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.Hand.Compose.Bridge.WcT2
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Prove.F7.RnViewM
import ConLecheX86.F2.Prove.F5.MkAppNKText
import ConLecheX86.F2.Compose.Supply.AsksWhole

open Kraken.X64

open X86WP (XHost XInfixAt)

/-! ## The bundle -/

namespace ConLecheX86.F2.Compose.Supply.KnotC3Wc

open ConLecheX86.Compose (HostOf)
open ConLecheX86.Model

abbrev RO : Program := ConLecheX86.Text.Version37.rodata

/-- The room every callee of the five this file chooses gets. -/
theorem room_ok : 65536 + 128 ≤ ConLecheX86.Prove.F7.cStackSlack := by
  unfold ConLecheX86.Prove.F7.cStackSlack; lia

/-- **`whnf_core`'s callee bundle `WhnfCore.Hyp` at every map and views, at the knot that runs the head machine** (`headKnot`, its callees `C` and
the comparison's body `dq` parameters), relative to `reduce_proj` (`hrp`), `iota_rec` (`hir`), `wm_proj` (`hpl`) and `wm_core` at its second start (`hag`) at the rank below, and the room's laws (`hroom`). -/
theorem whnfCoreHypH [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views)
    (C : EnvV → Bool → KnotH → ConLecheX86.Link.Head.WmFns) (dq : EnvV → Bool → KnotH → Nat → Handle → Handle → RM Bool)
    (hrp : ∃ nr : Nat, nr + 128 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
      ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
          (ConLecheX86.F2.Prove.Head.headKnot V.L2 C dq) (f + 1) →
        (ConLecheX86.F2.Prove.F7.WhnfCore.rpC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
          (ConLecheX86.F2.Prove.Head.headKnot V.L2 C dq) nr f).Meets 0 (Kraken.Labels.label! "reduce_proj"))
    (hir : ∃ ni : Nat, ni + 128 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
      ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
          (ConLecheX86.F2.Prove.Head.headKnot V.L2 C dq) (f + 1) →
        (ConLecheX86.F2.Prove.F7.WhnfCore.irC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
          (ConLecheX86.F2.Prove.Head.headKnot V.L2 C dq) ni f).Meets 0 (Kraken.Labels.label! "iota_rec"))
    (hpl : ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
          (ConLecheX86.F2.Prove.Head.headKnot V.L2 C dq) (f + 1) →
        (ConLecheX86.F2.Prove.Head.wmProjC V.L2 (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
          (ConLecheX86.F2.Prove.Head.headKnot V.L2 C dq) C 0 f f).Meets 0 (Kraken.Labels.label! "wm_proj"))
    (hroom : ConLecheX86.F2.Prove.Head.RoomOK (ConLecheX86.F2.Prove.View.WholeM.wholeStk M V.WL) C)
    (hag : ∀ f, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL))
          (ConLecheX86.F2.Prove.Head.headKnot V.L2 C dq) (f + 1) →
        (ConLecheX86.F2.Prove.Head.wmCore1C V.L2 (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
          (ConLecheX86.F2.Prove.Head.headKnot V.L2 C dq) C (ConLecheX86.F2.Prove.View.WholeM.wholeStk M V.WL) 0 f f).Meets 0 (Kraken.Labels.label! "wm_core")) :
    ∃ N : ConLecheX86.Prove.F7.WhnfCore.Needs,
      ConLecheX86.F2.Prove.F7.WhnfCore.Hyp (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (ConLecheX86.F2.Prove.Head.headKnot V.L2 C dq) ⟨V.L2, C, 4⟩ N := by
  obtain ⟨nr, hnr, hrpM⟩ := hrp
  obtain ⟨ni, hni, hirM⟩ := hir
  obtain ⟨_, p_wg⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_wcore_get
  obtain ⟨_, p_wp⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_wcore_put
  obtain ⟨_, p_ma⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_mk_app_n
  obtain ⟨_, p_app⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, p_lam⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, p_pi⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, p_bv⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, p_let⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, p_prj⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, p_ww⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  obtain ⟨_, p_ir⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  obtain ⟨_, p_ef⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3t_G6a1_env_find
  obtain ⟨_, p_sl⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3l_F5_Spine_code_len
  obtain ⟨_, p_sf⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3l_F5_Spine_code_fill
  have h_irr : (ConLecheX86.F2.Prove.F7.instRevRangeK
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) 65536).Meets 0
      (Kraken.Labels.label! "inst_rev_range_m") :=
    RangeMap.instRevRangeK_of_rangeCM M V.WL
      (fun st0 i0 dd => ConLecheX86.F2.Compose.Supply.StepWalk.rangeM_wk p_ir p_app p_lam p_pi p_bv p_let p_prj
        p_ww i0 st0 dd)
      65536 (by lia) ConLecheX86.F2.Compose.Supply.StepWalk.dm16_slack
  have h_irc : (ConLecheX86.F2.Prove.F7.instRevRangeCK
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) 65536).Meets 0
      (Kraken.Labels.label! "inst_rev_range_c") :=
    ConLecheX86.F2.Compose.Bridge.RangeKnotWM.instRevRangeCK_of_rangeShCM M V.WL
      (fun st0 i0 g dd => ConLecheX86.F2.Compose.Supply.StepWalk.rangeShM_wk p_ir p_app p_lam p_pi p_bv p_let p_prj
        p_ww i0 st0 g dd)
      65536 (by lia) ConLecheX86.F2.Compose.Supply.StepWalk.dm16_slack
  refine ⟨{ ng := 65536, np := 65536, nm := 65536, nr := nr, ni := ni, nrr := 65536, n1 := 65536 }, ?_⟩
  exact
    { get := ConLecheX86.F2.Compose.Bridge.Kept.wgetK_of_meets
        (W := ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL)
        (ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M V.WL) (ng := 65536) (by lia)
        (ConLecheX86.F2.Compose.F8.f8_kr_wcore_get (ro := RO) ConLecheX86.F2.Compose.F8.kr_x_get_in3
          ConLecheX86.F2.Compose.F8.lm_get_in3 ConLecheX86.F2.Compose.F8.kr_far_in3 ConLecheX86.F2.Compose.F8.kr_x2_in3 p_wg)
      put := ConLecheX86.F2.Compose.Bridge.Kept.wputK_of_meets
        (W := ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL)
        (ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M V.WL)
        (ConLecheX86.F2.Compose.Bridge.PutLawsWM.putLawsWithEnvM M V.WL) (np := 65536) (by lia)
        (ConLecheX86.F2.Compose.F8.f8_kr_wcore_put (ro := RO) ConLecheX86.F2.Compose.F8.res_walk_in3
          ConLecheX86.F2.Compose.F8.kr_fresh_in3 ConLecheX86.F2.Compose.F8.kr_x_put_in3
          ConLecheX86.F2.Compose.F8.lm_put_in3 ConLecheX86.F2.Compose.F8.kr_far_in3 p_wp)
      mkn := ConLecheX86.F2.Prove.F5.MkAppNK.mkAppNK_of_native p_ma
        (W := ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (nm := 65536) (dg := 0)
        ConLecheX86.Prove.Store.storeT2_keep (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 p_app)
        (by lia) (by lia)
      rp := hrpM
      ir := hirM
      irr := ConLecheX86.F2.Compose.Supply.AsksWhole.rangeM_of M V.WL 65536 h_irr
      irc := ConLecheX86.F2.Compose.Supply.AsksWhole.rangeC_of M V.WL 65536 h_irc
      i1 := ConLecheX86.F2.Compose.Supply.AsksWhole.inst1_of M V.WL 65536 <| Inst1Map.inst1K_of_native_plainM hM V.WL (Inst1Map.declWords_wholeM M V.WL) (nd := 65536) (by lia)
        ConLecheX86.F2.Compose.Supply.StepWalk.dm16_slack1
        (fun st0 vi0 dd => ConLecheX86.F2.Compose.Supply.StepWalk.inst1M_wk p_ir p_app p_lam p_pi p_bv p_let p_prj
          p_ww vi0 st0 dd)
      sl := ConLecheX86.F2.Prove.F5.Spine.spine_len_meets p_sl
      sf := ConLecheX86.F2.Prove.F5.Spine.spine_fill_meets p_sf
      ef := ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets p_ef
      hng := room_ok
      hnp := room_ok
      hnm := room_ok
      hnr := hnr
      hni := hni
      hnrr := room_ok
      hn1 := room_ok
      hKC := fun fe f e c d i => ConLecheX86.F2.Prove.Head.head_wc_slot V.L2 C dq fe f e c d i
      pl := hpl
      again := ⟨ConLecheX86.F2.Prove.View.WholeM.wholeStk M V.WL, hroom.no, hag⟩
      t2 := ConLecheX86.F2.Compose.Bridge.Kept.wcT2_of (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL)
        (ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M V.WL)
      far := ConLecheX86.F2.Compose.F8.f8_far_t2m (ro := RO) ConLecheX86.F2.Compose.F8.kr_far_in3 }

/-- **`whnf_core`'s callee bundle at every map and views, at the checker's knot**, relative to `reduce_proj`, `iota_rec` and `wm_proj` at the
rank below. -/
theorem whnfCoreHyp_c3 [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (hrp : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, KnotC3.ReduceProjAt M V)
    (hir : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, KnotC3.IotaRecAt M V)
    (hwp : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, KnotC3.WmProjAt M V)
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views) :
    KnotC3.WhnfCoreHypAt M V :=
  whnfCoreHypH M hM V ConLecheX86.F2.Prove.Head.wmF (ConLecheX86.F2.Prove.Head.dqF V.L2) (hrp M hM V) (hir M hM V) (hwp M hM V)
    (ConLecheX86.F2.Prove.Head.roomOK _) (fun f hb => (HeadWhole.head_whole M hM V hb).2.2.2 f 0 (Nat.le_refl f))

end ConLecheX86.F2.Compose.Supply.KnotC3Wc
