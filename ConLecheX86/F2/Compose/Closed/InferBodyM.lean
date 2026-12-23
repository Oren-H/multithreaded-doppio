import ConLecheX86Text.Version14
import ConLecheX86.Hand.Compose.Placed3.GenVarLs
import ConLecheX86.F2.Compose.Closed.InferBodyC3
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F7.FormerSortLoop
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Bridge.MakersM
import ConLecheX86.F2.Compose.Bridge.MakerKnotM
import ConLecheX86.F2.Compose.Supply.CallsMakers
import ConLecheX86.F2.Compose.Supply.DefeqArmsM
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Env.EnvFindX
import ConLecheX86.F2.Prove.F5c.LiftCtyM
import ConLecheX86.F2.Prove.F5c.CtyAt
import ConLecheX86.F2.Prove.Kept.CtGet
import ConLecheX86.F2.Prove.Kept.CtClosed
import ConLecheX86.F2.Prove.Store.MakersFull2
import ConLecheX86.F2.Compose.F5bCallees
import ConLecheX86.F2.Compose.Supply.LvlSubstKSupply
import ConLecheX86.F2.Compose.Bridge.AbsRangeKnotM
import ConLecheX86.F2.Compose.Bridge.AbsKnotM
import ConLecheX86.F2.Compose.Supply.Abs
import ConLecheX86.F2.Compose.Bridge.InstListIKnotM
import ConLecheX86.F2.Compose.Supply.StepWalk
import ConLecheX86.Hand.Lx.CtAtX
import ConLecheX86.Hand.Lx.EnvFindP
import ConLecheX86.Hand.Lx.Sim
import ConLecheX86.Hand.Lx.LiftCtyMX
import ConLecheX86.Hand.Compose.ILPXNativeC3

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Compose.Supply (cNeed cNeed_slack)

namespace ConLecheX86.F2.Compose.Closed.InferBodyM

abbrev C3 : Program := ConLecheX86.Text.Version14.code
abbrev RO : Program := ConLecheX86.Text.Version14.rodata

/-- The knot's view over the map. -/
abbrev KVm [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) : ConLecheX86.F2.Prove.F7.KView :=
  ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)

variable {V : ConLecheX86.F2.Compose.Views}

/-- **`AllF7i.infer_darg`'s field type at the map's knot view**. -/
theorem hdarg_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (L : ∀ [XHost], ConLecheX86.F2.Prove.View.WholeLaws V.L2)
    (hH : ∀ [XHost] (fe : ConLecheX86.Model.EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (KVm M L))
      (σ : ConLecheX86.Model.RState),
      ConLecheX86.F2.Prove.F7.KRep (KVm M L) fe x σ → ConLecheX86.F2.Prove.F7.Infer.InferH fe σ.store x.hs)
    (hL : ∀ [XHost] (fe : ConLecheX86.Model.EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (KVm M L))
      (σ : ConLecheX86.Model.RState),
      ConLecheX86.F2.Prove.F7.KRep (KVm M L) fe x σ → 83 ≤ x.hs.length) :
    ∀ [XHost] [HostOf C3 RO] {k : Nat} (n : Nat), XInfixAt ConLecheX86.Text.Version14.fn.infer k →
      ConLecheX86.F2.Prove.F7.KnotMeets (KVm M L) V.Knot n →
      (ConLecheX86.F2.Prove.F7.Infer.dargC (KVm M L) V.Knot n).Meets 0 (Kraken.Labels.label! "infer_darg") := by
  intro _ _ k n hk hKM
  exact ConLecheX86.F2.Prove.F7.Infer.Darg.darg_meets_f2 hk (KVm M L) V.Knot hH
    (fun fe x σ h => Nat.le_trans (by omega) (hL fe x σ h)) n hKM

/-- **`former_sort_loop`'s field type at the map's knot view**. -/
theorem hfsl_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (L : ∀ [XHost], ConLecheX86.F2.Prove.View.WholeLaws V.L2)
    (hfv : ∀ [XHost] [HostOf C3 RO], (ConLecheX86.F2.Prove.F7.mkFVarK (KVm M L) cNeed).Meets 0
      (Kraken.Labels.label! "st_mk_fvar"))
    (hin : ∀ [XHost] [HostOf C3 RO], (ConLecheX86.F2.Prove.F7.inst1K (KVm M L) cNeed).Meets 0
      (Kraken.Labels.label! "inst1_m")) :
    ∀ [XHost] [HostOf C3 RO] {k : Nat} (n : Nat),
      XInfixAt ConLecheX86.Text.F2.fn.former_sort_loop k →
      ConLecheX86.F2.Prove.F7.KnotMeets (KVm M L) V.Knot n →
      (ConLecheX86.F2.Prove.F7.formerSortLoopC (KVm M L) V.Knot n).Meets 0
        (Kraken.Labels.label! "former_sort_loop") := by
  intro _ _ k n hk hK
  exact ConLecheX86.F2.Prove.F7.FormerSortLoop.former_sort_loop_meets (V := KVm M L) (K := V.Knot) hk n cNeed
    (by decide) hK hfv hin

theorem hguard_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (L : ∀ [XHost], ConLecheX86.F2.Prove.View.WholeLaws V.L2)
    (hH : ∀ [XHost] (fe : ConLecheX86.Model.EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (KVm M L))
      (σ : ConLecheX86.Model.RState),
      ConLecheX86.F2.Prove.F7.KRep (KVm M L) fe x σ → ConLecheX86.F2.Prove.F7.Infer.InferH fe σ.store x.hs)
    (hL : ∀ [XHost] (fe : ConLecheX86.Model.EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (KVm M L))
      (σ : ConLecheX86.Model.RState),
      ConLecheX86.F2.Prove.F7.KRep (KVm M L) fe x σ → 83 ≤ x.hs.length)
    (KL : ∀ [XHost], ConLecheX86.F2.Compose.Bridge.Kept.KeptLbv V.L2 (KVm M L)
      (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M L).withEnv)
    (hilp : ∀ [XHost] [HostOf C3 RO], (ConLecheX86.F2.Prove.F7.instLPK (KVm M L) cNeed).Meets 0
      (Kraken.Labels.label! "inst_lparams"))
    (hil : ∀ [XHost] [HostOf C3 RO], (ConLecheX86.F2.Prove.F7.Infer.GuardSig.instListI (KVm M L) cNeed).Meets 0
      (Kraken.Labels.label! "inst_list"))
    (hfv : ∀ [XHost] [HostOf C3 RO], (ConLecheX86.F2.Prove.F7.mkFVarK (KVm M L) cNeed).Meets 0
      (Kraken.Labels.label! "st_mk_fvar"))
    (hin : ∀ [XHost] [HostOf C3 RO], (ConLecheX86.F2.Prove.F7.inst1K (KVm M L) cNeed).Meets 0
      (Kraken.Labels.label! "inst1_m"))
    (hz : ∀ [XHost] [HostOf C3 RO], ConLecheX86.F2.Prove.Lvl.Zeroness.zC.Meets 0
      (Kraken.Labels.label! "lvl_zeroness"))
    (hzww : ∀ [XHost] [HostOf C3 RO], ConLecheX86.F2.Prove.Lvl.Zww.zwwC.Meets 0
      (Kraken.Labels.label! "lvl_zero_where_zero"))
    (hef : ∀ [XHost] [HostOf C3 RO], ConLecheX86.F2.Prove.Env.envFindC.Meets 0
      (Kraken.Labels.label! "env_find"))
    (hbi : ∀ [XHost] [HostOf C3 RO], ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.Meets 0
      (Kraken.Labels.label! "has_loose_bvar_in"))
    (hbv : ∀ [XHost] [HostOf C3 RO], ConLecheX86.F2.Prove.F5.Read.hasLooseBVarC.Meets 0
      (Kraken.Labels.label! "has_loose_bvar"))
    (guard_meets : ∀ [XHost] {k : Nat}, XInfixAt ConLecheX86.Text.Version14.fn.infer k →
      ∀ (KR : ConLecheX86.F2.Compose.Bridge.Kept.KeptKRel V.L2 (KVm M L))
        (_KL : ConLecheX86.F2.Compose.Bridge.Kept.KeptLbv V.L2 (KVm M L) KR) (n : Nat),
      ConLecheX86.F2.Prove.F7.KnotMeets (KVm M L) V.Knot n →
      (∀ (fe : ConLecheX86.Model.EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (KVm M L)) (σ : ConLecheX86.Model.RState),
        ConLecheX86.F2.Prove.F7.KRep (KVm M L) fe x σ → ConLecheX86.F2.Prove.F7.Infer.InferH fe σ.store x.hs) →
      (∀ (fe : ConLecheX86.Model.EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (KVm M L)) (σ : ConLecheX86.Model.RState),
        ConLecheX86.F2.Prove.F7.KRep (KVm M L) fe x σ → 83 ≤ x.hs.length) →
      (ConLecheX86.F2.Prove.F7.instLPK (KVm M L) cNeed).Meets 0 (Kraken.Labels.label! "inst_lparams") →
      (ConLecheX86.F2.Prove.F7.formerSortLoopC (KVm M L) V.Knot n).Meets 0
        (Kraken.Labels.label! "former_sort_loop") →
      (ConLecheX86.F2.Prove.F7.Infer.GuardSig.instListI (KVm M L) cNeed).Meets 0
        (Kraken.Labels.label! "inst_list") →
      (ConLecheX86.F2.Prove.F7.mkFVarK (KVm M L) cNeed).Meets 0 (Kraken.Labels.label! "st_mk_fvar") →
      (ConLecheX86.F2.Prove.F7.inst1K (KVm M L) cNeed).Meets 0 (Kraken.Labels.label! "inst1_m") →
      ConLecheX86.F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness") →
      ConLecheX86.F2.Prove.Lvl.Zww.zwwC.Meets 0 (Kraken.Labels.label! "lvl_zero_where_zero") →
      ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find") →
      ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in") →
      ConLecheX86.F2.Prove.F5.Read.hasLooseBVarC.Meets 0 (Kraken.Labels.label! "has_loose_bvar") →
      (ConLecheX86.F2.Prove.F7.Infer.GuardSig.guardC2 (KVm M L) V.Knot n).Meets 0
        (Kraken.Labels.label! "infer_guard")) :
    ∀ [XHost] [HostOf C3 RO] {k : Nat} (n : Nat), XInfixAt ConLecheX86.Text.Version14.fn.infer k →
      ConLecheX86.F2.Prove.F7.KnotMeets (KVm M L) V.Knot n →
      (ConLecheX86.F2.Prove.F7.Infer.GuardSig.guardC2 (KVm M L) V.Knot n).Meets 0
        (Kraken.Labels.label! "infer_guard") := by
  intro _ _ k n hk hKM
  obtain ⟨kfsl, hkfsl⟩ := ConLecheX86.F2.Compose.Closed.InferBodyC3.hpfsl_c3
  exact guard_meets hk (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M L).withEnv KL n hKM hH hL hilp
    (hfsl_c3M M L hfv hin n hkfsl hKM) hil hfv hin hz hzww hef hbi hbv

theorem hms_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (L : ∀ [XHost], ConLecheX86.F2.Prove.View.WholeLaws V.L2) :
    ∀ [XHost] [HostOf C3 RO], (ConLecheX86.F2.Prove.F7.Infer.mkSortK (KVm M L) cNeed).Meets 0
      (Kraken.Labels.label! "st_mk_sort") := by
  intro _ _
  exact ConLecheX86.F2.Compose.Bridge.MakersM.mkSortK_of_mkSortCM M L
    (ConLecheX86.F2.Compose.Supply.PartCalls.mkSortC_at_call (ro := RO)
      ConLecheX86.F2.Compose.Placed3.inf3_st_mk_sort) cNeed

theorem hfv_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (L : ∀ [XHost], ConLecheX86.F2.Prove.View.WholeLaws V.L2) :
    ∀ [XHost] [HostOf C3 RO], (ConLecheX86.F2.Prove.F7.mkFVarK (KVm M L) cNeed).Meets 0
      (Kraken.Labels.label! "st_mk_fvar") := by
  intro _ _
  exact ConLecheX86.F2.Compose.Bridge.MakerKnotM.mkFVarK_of_mkFVarCM M L
    (ConLecheX86.F2.Compose.Supply.PartCalls.mkFVarC_at_call (ro := RO)
      ConLecheX86.F2.Compose.Placed3.inf3_st_mk_fvar) cNeed

theorem hpi_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (L : ∀ [XHost], ConLecheX86.F2.Prove.View.WholeLaws V.L2) :
    ∀ [XHost] [HostOf C3 RO], (ConLecheX86.F2.Prove.F7.Infer.mkPiK (KVm M L) cNeed).Meets 0
      (Kraken.Labels.label! "st_mk_pi") := by
  intro _ _
  exact ConLecheX86.F2.Compose.Bridge.MakersM.mkPiK_of_mkPiCM M L
    (ConLecheX86.F2.Compose.Supply.PartCalls.mkPiC_at_call (ro := RO)
      ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi) cNeed

theorem hls_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (L : ∀ [XHost], ConLecheX86.F2.Prove.View.WholeLaws V.L2) :
    ∀ [XHost] [HostOf C3 RO], (ConLecheX86.F2.Prove.F7.Infer.mkLSuccK (KVm M L) cNeed).Meets 0
      (Kraken.Labels.label! "st_mk_lsucc") := by
  intro _ _
  exact ConLecheX86.F2.Compose.Bridge.MakersM.mkLSuccK_of_mkLSuccCM M L
    (ConLecheX86.F2.Compose.Supply.PartCalls.mkLSuccC_at_call (ro := RO)
      ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lsucc) cNeed

theorem hli_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (L : ∀ [XHost], ConLecheX86.F2.Prove.View.WholeLaws V.L2) :
    ∀ [XHost] [HostOf C3 RO], (ConLecheX86.F2.Prove.F7.Infer.mkLIMaxK (KVm M L) cNeed).Meets 0
      (Kraken.Labels.label! "st_mk_limax") := by
  intro _ _
  exact ConLecheX86.F2.Compose.Bridge.MakersM.mkLIMaxK_of_mkLIMaxCM M L
    (ConLecheX86.F2.Compose.Supply.PartCalls.mkLIMaxC_at_call (ro := RO)
      ConLecheX86.F2.Compose.Placed3.inf3_st_mk_limax) cNeed

theorem hlo_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (L : ∀ [XHost], ConLecheX86.F2.Prove.View.WholeLaws V.L2) :
    ∀ [XHost] [HostOf C3 RO], (ConLecheX86.F2.Prove.F7.litOkK (KVm M L) cNeed).Meets 0
      (Kraken.Labels.label! "lit_ok") := by
  intro _ _
  obtain ⟨_, hklo⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_lit_ok
  obtain ⟨_, hkef⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_env_find
  exact ConLecheX86.F2.Compose.Supply.DefeqArmsM.litOkK_wholeM M L hklo
    (ConLecheX86.F2.Prove.Env.EnvFindX.env_find_meetsX hkef) (by decide)

theorem hct_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (L : ∀ [XHost], ConLecheX86.F2.Prove.View.WholeLaws V.L2) :
    ∀ [XHost] [HostOf C3 RO], (ConLecheX86.F2.Prove.F5c.constTyAtK (KVm M L)).Meets 0
      (Kraken.Labels.label! "const_ty_at") := by
  intro _ _
  obtain ⟨_, hkct⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_const_ty_at
  obtain ⟨_, hkef⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_env_find
  obtain ⟨_, hkcg⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_ctty_get
  obtain ⟨_, hkvg⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_ctval_get
  obtain ⟨_, hkcp⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_ctty_put
  obtain ⟨_, hkvp⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_ctval_put
  obtain ⟨_, hkfr⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_fresh
  obtain ⟨_, hkrw⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_res_walk
  exact ConLecheX86.F2.Prove.F5c.Lift.CtyM.LX.ctyKX_plain_dwM M L (fun i0 =>
    ConLecheX86.F2.Prove.F5c.CtAt.const_ty_at_meets hkct
      { ctyGet := ConLecheX86.F2.Prove.Kept.kr_ctty_get_meets_f2 hkcg
        cvalGet := ConLecheX86.F2.Prove.Kept.kr_ctval_get_meets_f2 hkvg
        find := ConLecheX86.Hand.Lx.EnvFindP.env_find_meets_p hkef
        ilp := ConLecheX86.F2.Compose.Supply.ILPXNativeC3.ilpx_native_c3 i0
        ctyPut := ConLecheX86.F2.Prove.Kept.CtPut.kr_ctty_put_meets_f2 hkcp hkfr hkrw
        cvalPut := ConLecheX86.F2.Prove.Kept.CtPut.kr_ctval_put_meets_f2 hkvp hkfr hkrw }
      (fun R hwf h => ConLecheX86.Hand.Lx.LxOK.res R hwf h))

theorem har_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (L : ∀ [XHost], ConLecheX86.F2.Prove.View.WholeLaws V.L2) :
    ∀ [XHost] [HostOf C3 RO], (ConLecheX86.F2.Prove.F7.Infer.absRangeI (KVm M L) cNeed).Meets 0
      (Kraken.Labels.label! "abs_range") := by
  intro _ _
  obtain ⟨_, hk⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_abs_range
  obtain ⟨_, hap⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, hla⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, hpi⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, hbv⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, hle⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, hpr⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, hwr⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  exact ConLecheX86.F2.Compose.Bridge.AbsRangeKnotM.absRangeI_of_nativeM M L (dm := 0) (by decide)
    ConLecheX86.F2.Compose.Supply.Abs.dm0_slack48
    (fun st0 vi0 dd =>
      ConLecheX86.F2.Compose.Supply.Abs.absRange_native hk hap hla hpi hbv hle hpr hwr st0 vi0 dd)

theorem hab_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (L : ∀ [XHost], ConLecheX86.F2.Prove.View.WholeLaws V.L2) :
    ∀ [XHost] [HostOf C3 RO], (ConLecheX86.F2.Prove.F7.Infer.abs1I (KVm M L) cNeed).Meets 0
      (Kraken.Labels.label! "abs1") := by
  intro _ _
  obtain ⟨_, hk⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_abs_range
  obtain ⟨_, hap⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, hla⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, hpi⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, hbv⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, hle⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, hpr⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, hwr⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  exact ConLecheX86.F2.Compose.Bridge.AbsKnotM.abs1I_of_nativeM M L (dm := 0) (by decide)
    ConLecheX86.F2.Compose.Supply.Abs.dm0_slack48
    (fun st0 vi0 dd =>
      ConLecheX86.F2.Compose.Supply.Abs.abs1_native hk hap hla hpi hbv hle hpr hwr st0 vi0 dd)

theorem hil_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (L : ∀ [XHost], ConLecheX86.F2.Prove.View.WholeLaws V.L2) :
    ∀ [XHost] [HostOf C3 RO], (ConLecheX86.F2.Prove.F7.Infer.GuardSig.instListI (KVm M L) cNeed).Meets 0
      (Kraken.Labels.label! "inst_list") := by
  intro _ _
  obtain ⟨_, hka⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, hkl⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, hkp⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, hkb⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, hke⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, hkj⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, hkw⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  obtain ⟨_, hk⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  obtain ⟨_, hkil⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_inst_list
  exact ConLecheX86.F2.Compose.Bridge.InstListIKnotM.instListI_of_rangeCM M L (dm := 0)
    (fun st0 i0 g dd =>
      ConLecheX86.F2.Compose.Supply.StepWalk.instList_wk hkil hk hka hkl hkp hkb hke hkj hkw i0 st0 g dd)
    cNeed (by decide) ConLecheX86.F2.Compose.Supply.StepWalk.dm0_slack

end ConLecheX86.F2.Compose.Closed.InferBodyM
