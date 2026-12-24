import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Supply.DefeqArmsMDis
import ConLecheX86.F2.Compose.Supply.Irr
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Bridge.LvlM
import ConLecheX86.F2.Compose.Supply.PartLvl
import ConLecheX86.F2.Compose.Values.F2C3
import ConLecheX86.F2.Compose.F8
import ConLecheX86.F2.Compose.FieldsF4b
import ConLecheX86.F2.Compose.FieldsF4c
import ConLecheX86.F2.Compose.Closed.RuleReadsC3R
import ConLecheX86.F2.Prove.View.Laws.LKeep
import ConLecheX86.F2.Compose.Values.SpineArm.NativeDis
import ConLecheX86.F2.Compose.Closed.ReduceNatOutC3MDis5
import ConLecheX86.F2.Compose.F7Edges.F7Edges10UnfoldDefM
import ConLecheX86.F2.Compose.Supply.CtCalleesC3Dis
import ConLecheX86.Hand.Compose.CtCalleesXC3Dis
import ConLecheX86.F2.Compose.Supply.WalkRangeM
import ConLecheX86.F2.Compose.F7Edges.F7Edges08BindersOutM
import ConLecheX86.F2.Compose.Supply.HSlotsM
import ConLecheX86.F2.Compose.Bridge.NatPredKMClosed
import ConLecheX86.F2.Compose.Closed.NatPred
import ConLecheX86.F2.Compose.Closed.ProjLitOutM
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Closed.StepSpine
import ConLecheX86.F2.Prove.F5.MkAppNK
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Prove.F7.ReduceProjMain
import ConLecheX86.F2.Prove.F7.Field16.Meets
import ConLecheX86.F2.Prove.F7.KnotRefl
import ConLecheX86.F2.Compose.Bridge.MkProjKM
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Compose.Knot.PlugLit
import ConLecheX86.F2.Compose.Knot.PlugMask
import ConLecheX86.F2.Compose.Bridge.StrExpKnot
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Compose.Supply.StuckEtaMClosed
import ConLecheX86.F2.Compose.Bridge.MakerKnotM
import ConLecheX86.F2.Compose.Bridge.MakerAppM
import ConLecheX86.F2.Compose.Bridge.Inst1MKnotM
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Supply.StepWalk
import ConLecheX86.F2.Prove.Store.GenMkFull2
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq
import ConLecheX86.F2.Prove.F7.CtxK
import ConLecheX86.F2.Compose.Supply.ZeroWordsText
import ConLecheX86.F2.Prove.F7.DqLastText
import ConLecheX86.F2.Prove.Kept.PairFarText
import ConLecheX86.F2.Prove.View.StkWhole
import ConLecheX86.Hand.Compose.DefeqPairPutKept

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)
open ConLecheX86.F2.Prove.View (WholeLaws)
open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Compose (Views F7Shared DefeqArmsOutM)
open ConLecheX86.F2.Compose.Bridge.KnotArmsM (KV)
open ConLecheX86.F2.Prove.F7.KnotWc (Km)

namespace ConLecheX86.F2.Compose.Supply.DefeqArmsMDis

theorem _root_.ConLecheX86.F2.Compose.Closed.KnotDB.lvl_equiv_native_c3 [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] (V : Views) :
    ∀ vi0 : StoreTImg,
      (ConLecheX86.F2.Prove.Lvl.EquivN.equivNC (ConLecheX86.Hand.Prove.Lvl.LlqT.llqT (ConLecheX86.F2.Compose.Bridge.wTg vi0))).Meets 0
        (Kraken.Labels.label! "lvl_equiv") := fun vi0 =>
  ConLecheX86.F2.Compose.Supply.lvl_equiv_native
    (code := ConLecheX86.Text.Version37.code) (ro := ConLecheX86.Text.Version37.rodata) (V := V)
    (fun hk => ConLecheX86.F2.Compose.Values.F2C3.st_mk_lsucc_c3 (ro := ConLecheX86.Text.Version37.rodata) hk)
    (fun hk => ConLecheX86.F2.Compose.Values.F2C3.st_mk_lmax_c3 (ro := ConLecheX86.Text.Version37.rodata) hk)
    (fun hk => ConLecheX86.F2.Compose.Values.F2C3.st_mk_limax_c3 (ro := ConLecheX86.Text.Version37.rodata) hk)
    (fun hk => ConLecheX86.F2.Compose.Values.F2C3.st_mk_lzero_c3 (ro := ConLecheX86.Text.Version37.rodata) hk)
    (ConLecheX86.F2.Compose.F8.allF8_of3 (ro := ConLecheX86.Text.Version37.rodata) V)
    (ConLecheX86.F2.Compose.allF4b ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata V)
    (ConLecheX86.F2.Compose.allF4cLeq ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata V).lvl_leq_core
    ConLecheX86.F2.Compose.Placed3.inf3_lvl_equiv
    ConLecheX86.F2.Compose.Placed3.inf3_lvl_simplify
    ConLecheX86.F2.Compose.Placed3.inf3_lvl_leq
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lsucc
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lmax
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_limax
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lzero
    ConLecheX86.F2.Compose.Placed3.inf3_leqv_get
    ConLecheX86.F2.Compose.Placed3.inf3_leqv_put
    ConLecheX86.F2.Prove.View.lkeep_storeT
    (fun i0 => ConLecheX86.F2.Compose.Closed.PartRuleReads.lvl_subst_c3 i0)
    vi0

theorem _root_.ConLecheX86.F2.Compose.Closed.KnotDB.oA_c3 [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (hfree : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views), ConLecheX86.F2.Prove.F7.CtxFree (KV M V.WL))
    (hco : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views),
        (ConLecheX86.F2.Prove.F7.ctxOpenC (KV M V.WL) ConLecheX86.Compose.Supply.cNeed).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (f_si : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb → ∀ V : ConLecheX86.F2.Compose.Views,
        ∀ [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] {k : Nat} (n : Nat),
        XInfixAt ConLecheX86.Text.Version37.fn.stuck_irrel k →
        KnotBelow (KV M V.WL) (Km V.L2) (n + 1) →
        (armC (KV M V.WL) (Km V.L2) ConLecheX86.Model.M3c.stuckIrrelHF2 n).Meets 0
          (Kraken.Labels.label! "stuck_irrel"))
    (huwl : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb → ∀ V : ConLecheX86.F2.Compose.Views, ∀ n : Nat,
        KnotBelow (KV M V.WL) (Km V.L2) (n + 1) →
        (ConLecheX86.F2.Prove.F7.Loop.uwlC (KV M V.WL) (Km V.L2) (ConLecheX86.F2.Prove.Head.UWm V.L2) n 4096).Meets 0
          (Kraken.Labels.label! "unfold_whnf_c")) :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb → ∀ V : ConLecheX86.F2.Compose.Views,
      ∀ g : Nat, ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
        (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (g + 1) → ConLecheX86.F2.Compose.BodyBelowM M V.WL g →
        ConLecheX86.F2.Compose.DefeqArmsOutM M V.WL g := by
  intro M _ hM V g hKB hlow
  obtain ⟨_, hkq⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_quick_defeq
  obtain ⟨_, hkl⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_lazy_delta
  obtain ⟨_, hkp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_defeq_proj_pair
  obtain ⟨_, hkb⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_defeq_binders
  obtain ⟨_, hkst⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_lazy_delta_step
  obtain ⟨_, hks⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_defeq_spine
  obtain ⟨_, hklp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_lazy_delta_proj
  obtain ⟨_, hko⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_defeq_offset
  obtain ⟨_, hkdl⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_defeq_list
  obtain ⟨_, hkds⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_defeq_stuck
  obtain ⟨_, hksi⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_stuck_irrel
  obtain ⟨_, hkec⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_eta_cert
  obtain ⟨_, hkle⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_lvl_equiv_list
  obtain ⟨_, hklv⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_lvl_equiv
  obtain ⟨_, hklo⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_lit_ok
  obtain ⟨_, hkr⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_reduce_nat
  obtain ⟨_, hku⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_unfold_def
  obtain ⟨_, hef⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_env_find
  have hll : ∀ m : Nat, (F2.Prove.Lvl.Equiv.equivListK (KV M V.WL) m).Meets 0
      (Kraken.Labels.label! "lvl_equiv_list") := fun m =>
    ConLecheX86.F2.Compose.Bridge.LvlM.lvl_equiv_list_meetsK_closedM M V.WL
      (ConLecheX86.F2.Compose.Values.SpineArm.native_equivList_c3_closed V) m
  have hlv : ∀ m : Nat, (lvlEquivC (KV M V.WL) m).Meets 0 (Kraken.Labels.label! "lvl_equiv") := fun m =>
    ConLecheX86.F2.Compose.Bridge.LvlM.lvl_equiv_meetsK_closedM M V.WL
      (ConLecheX86.F2.Compose.Closed.KnotDB.lvl_equiv_native_c3 V) m
  have oR : ConLecheX86.F2.Prove.F7.ReduceNat.RnView (KV M V.WL) ∧
      ∃ nd : Nat, nd ≤ 65536 ∧
        (ConLecheX86.F2.Prove.F7.ReduceNat.litNatK (KV M V.WL) nd).Meets 0 (Kraken.Labels.label! "lit_ok") ∧
        (ConLecheX86.F2.Prove.F7.ReduceNat.succK (KV M V.WL) nd).Meets 0 (Kraken.Labels.label! "nat_succ") ∧
        (ConLecheX86.F2.Prove.F7.ReduceNat.binopK (KV M V.WL) nd).Meets 0 (Kraken.Labels.label! "nat_binop") ∧
        (mkNatLitK (KV M V.WL) nd).Meets 0 (Kraken.Labels.label! "st_mk_natlit") :=
    ConLecheX86.F2.Compose.ReduceNatC3MDis5.reduceNatOut_c3M_dis5 M hM V
  have oU : ∃ nd : Nat, nd ≤ 65536 ∧
      (F2.Prove.F5c.constValAtK (KV M V.WL)).Meets 0 (Kraken.Labels.label! "const_val_at") ∧
        (ConLecheX86.F2.Prove.F7.UnfoldDef.mkAppNK (KV M V.WL) nd).Meets 0 (Kraken.Labels.label! "mk_app_n") :=
    ConLecheX86.F2.Compose.Values.PartUnfoldDefM.unfoldDefOut_c3M' (V := V) M
      ConLecheX86.F2.Compose.Supply.CtCalleesC3Dis.allF5_of_c3_holds
      (fun V => ConLecheX86.Hand.Compose.CtCalleesXC3Dis.ctCalleesX_c3_closed V)
  have oB : (ConLecheX86.F2.Prove.F7.instRevRangeCK (KV M V.WL) ConLecheX86.F2.Prove.F7.Binders.calleeNeed).Meets 0
        (Kraken.Labels.label! "inst_rev_range_c") ∧
      (ConLecheX86.F2.Prove.F7.ctxOpenC (KV M V.WL) ConLecheX86.F2.Prove.F7.Binders.calleeNeed).Meets 0
        (Kraken.Labels.label! "ctx_open") ∧ ConLecheX86.F2.Prove.F7.CtxFree (KV M V.WL) :=
    by
    obtain ⟨_, hkir⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_inst_rev_m
    obtain ⟨_, hka3⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
    obtain ⟨_, hkl3⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_lam
    obtain ⟨_, hkp3⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_pi
    obtain ⟨_, hkb3⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_bvar
    obtain ⟨_, hke3⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_let
    obtain ⟨_, hkj3⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj
    obtain ⟨_, hkw3⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
    exact ⟨ConLecheX86.F2.Compose.Supply.WalkRangeM.instRevRangeC_fieldM M V hka3 hkl3 hkp3 hkb3 hke3 hkj3 hkw3
        ConLecheX86.F2.Prove.F7.Binders.calleeNeed hkir
        (by simp only [ConLecheX86.F2.Prove.F7.Binders.calleeNeed]; lia),
      ConLecheX86.F2.Compose.F7Edges08M.ctxOpenC_need
        (by simp only [ConLecheX86.Compose.Supply.cNeed, ConLecheX86.F2.Prove.F7.Binders.calleeNeed]; lia) (hco M V), hfree M V⟩
  have oO : ConLecheX86.F2.Prove.F7.Arm.HSlots (KV M V.WL) ∧
      ∃ nd : Nat, nd + 32 ≤ cStackSlack ∧
        (ConLecheX86.F2.Prove.F7.Offset.natPredC (KV M V.WL) nd).Meets 0 (Kraken.Labels.label! "nat_pred") :=
    ⟨ConLecheX86.F2.Compose.Supply.hslots_of_hOKWM (L := V.WL) M, 32,
      by simp only [ConLecheX86.Prove.F7.cStackSlack]; lia,
      ConLecheX86.F2.Compose.Bridge.NatKM.natPredK_wholeM_closed M hM V.WL (nd := 32) (by lia)
        (ConLecheX86.F2.Compose.Closed.NatPred.nat_pred_closed_c3 (ro := ConLecheX86.Text.Version37.rodata) 0
          (by decide))⟩
  obtain ⟨_, hsl⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_G7e2_str_lit_to_ctor
  have hsc : (strLitK (KV M V.WL) 65536).Meets 0 (Kraken.Labels.label! "str_lit_to_ctor") :=
    ConLecheX86.F2.Compose.Closed.ProjLitOutM.strLitK_closedM M (code := ConLecheX86.Text.Version37.code)
      (ro := ConLecheX86.Text.Version37.rodata) (V := V)
      ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
      ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_natlit
      ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_gen_fix hsl
  obtain ⟨_, hkrp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_reduce_proj
  obtain ⟨_, hkfp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_env_find_proj
  obtain ⟨_, hkma⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_mk_app_n
  obtain ⟨_, hkapp⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  have hKg : KnotMeets (KV M V.WL) (Km V.L2) g := hKB g (Nat.lt_succ_self g)
  have hrp : (ConLecheX86.F2.Prove.F7.rpC (KV M V.WL) (Km V.L2) g).Meets 0
      (Kraken.Labels.label! "reduce_proj") := by
    obtain ⟨nd, hnd, hlp⟩ := ConLecheX86.F2.Compose.Knot.PlugLit.litProjAt M hM V
    exact ConLecheX86.F2.Prove.F7.ReduceProj.reduce_proj_meets
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (Km V.L2) hkrp g hnd hlp
      (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets hef)
  obtain ⟨_, hkso⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_str_of_list
  obtain ⟨_, hkbe⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_byte_env
  obtain ⟨_, hkns⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_nat_shape
  have hsx : (ConLecheX86.F2.Prove.F7.strExpK (KV M V.WL) 65536).Meets 0
      (Kraken.Labels.label! "str_of_list_expand") :=
    ConLecheX86.F2.Prove.F7.StrOfList.str_of_list_expand_meetsK M V.WL hkso hkbe hkfp hkns
      (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets hef) (by lia) (Nat.le_refl _) hsc
  obtain ⟨_, hkpf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_proj_field
  obtain ⟨_, hkpj⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, hkir⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_inst_rev_m
  obtain ⟨_, hka3⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
  obtain ⟨_, hkl3⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_lam
  obtain ⟨_, hkp3⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_pi
  obtain ⟨_, hkb3⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_bvar
  obtain ⟨_, hke3⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_let
  obtain ⟨_, hkj3⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj
  obtain ⟨_, hkw3⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  have hin : (ConLecheX86.F2.Prove.F7.inst1K (KV M V.WL) ConLecheX86.Compose.Supply.cNeed).Meets 0
      (Kraken.Labels.label! "inst1_m") :=
    ConLecheX86.F2.Compose.Bridge.L18M.inst1K_of_native_plainM hM V.WL
      (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M V.WL) (dm := 16)
      (by simp only [ConLecheX86.Compose.Supply.cNeed]; lia)
      (by simp only [ConLecheX86.Prove.F7.cStackSlack]; lia)
      (fun st0 vi0 g dd =>
        ConLecheX86.F2.Compose.Supply.StepWalk.inst1M_wk hkir hka3 hkl3 hkp3 hkb3 hke3 hkj3 hkw3 vi0 st0 g dd)
  have hap : (ConLecheX86.F2.Prove.F7.mkAppK (KV M V.WL) ConLecheX86.Compose.Supply.cNeed).Meets 0
      (Kraken.Labels.label! "st_mk_app") :=
    ConLecheX86.F2.Compose.Bridge.MakerAppM.mkAppK_of_mkAppCM M V.WL
      (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 hkapp) ConLecheX86.Compose.Supply.cNeed
  have hfield : (ConLecheX86.F2.Prove.F7.ProjField.fieldC (KV M V.WL) (Km V.L2) g).Meets 0 (Kraken.Labels.label! "proj_field") :=
    ConLecheX86.F2.Prove.F7.ProjField16.proj_field_meets (Km V.L2) (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) 1024 1024
      (ConLecheX86.F2.Compose.Knot.PlugMask.maskNeed 288) hkpf g
      (by simp only [ConLecheX86.Prove.F7.cStackSlack]; lia) (by simp only [ConLecheX86.Prove.F7.cStackSlack]; lia)
      (by simp only [ConLecheX86.F2.Compose.Knot.PlugMask.maskNeed, ConLecheX86.Prove.F7.cStackSlack]; lia)
      (ConLecheX86.F2.Compose.Knot.PlugMask.maskAt M hM V)
      (ConLecheX86.F2.Compose.Bridge.L10M.mkProjK_wholeM M V.WL (ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 hkpj) 1024)
      (ConLecheX86.F2.Compose.Bridge.MakerAppM.mkAppK_of_mkAppCM M V.WL (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 hkapp) 1024)
      hKg.whnfCore hKg.defeq
  have hec : ∀ {k : Nat} (n : Nat), XInfixAt ConLecheX86.Text.Version37.fn.eta_cert k →
      KnotMeets (KV M V.WL) (Km V.L2) n →
      (etaCertC (KV M V.WL) (Km V.L2) n).Meets 0 (Kraken.Labels.label! "eta_cert") :=
    fun n hk hK => ConLecheX86.F2.Compose.etaCert_ofM_closed M V.WL (hfree M V) (hco M V) hin hap n hk hK
  obtain ⟨_, hkdq⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_dq_last
  obtain ⟨_, hkpm⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_pm_far
  have hlast : (ConLecheX86.F2.Prove.F7.DqLast.lastC (KV M V.WL) (Km V.L2) g).Meets 0 (Kraken.Labels.label! "dq_last") :=
    ConLecheX86.F2.Prove.F7.DqLast.dq_last_meets (KV M V.WL) (Km V.L2)
      (bodyF := ConLecheX86.F2.Prove.F7.DefeqStated.bodyU (ConLecheX86.F2.Prove.Head.UWm V.L2))
      hkdq (ConLecheX86.F2.Prove.F7.KnotWc.m3_defeq_slot V.L2)
      (ConLecheX86.Hand.Compose.DefeqPairKept.pairOfKept (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL))
      (ConLecheX86.Hand.Compose.DefeqPairKept.pairPutI_whole M V.WL)
      (ConLecheX86.F2.Prove.F7.SwView.of_stk (ConLecheX86.F2.Prove.View.WholeM.wholeStk M V.WL))
      (ConLecheX86.F2.Prove.Kept.PairFar.pm_far_meets_text hkpm) (ConLecheX86.F2.Prove.Kept.PairFar.pm_over_meets_text hkpm)
      g hlow hKg.defeq (f_si M hM V g hksi hKB)
  exact defeqArmsOut_of_below_fieldsM_dis (Km V.L2) (ConLecheX86.F2.Prove.Head.UWm V.L2) M V.WL (code := ConLecheX86.Text.Version37.code)
    (ro := ConLecheX86.Text.Version37.rodata)
    (f_si M hM V) (fun n hk hK => hec n hk hK) (fun _ m => hlv m) (fun _ m => hll m)
    hkq hkl hkp hkb hkst hks hklp hko hkdl hkds hksi hkec hkle hklv hklo hkr hku
    oB oO (hll fuelTop) oR oU
    ConLecheX86.F2.Compose.Supply.Irr.shared_checker3
    (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets hef) g hKB
    hrp hsx hfield (ConLecheX86.F2.Prove.F7.KnotRefl.km_defeq_refl V.L2) hlast (huwl M hM V g hKB) (ConLecheX86.F2.Compose.Knot.PlugLit.reduceByteAt M hM V g hKB)

end ConLecheX86.F2.Compose.Supply.DefeqArmsMDis
