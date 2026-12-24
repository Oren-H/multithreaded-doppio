import ConLecheX86.F2.Compose.Supply.KnotC3IotaFlat
import ConLecheX86.Hand.Compose.ILPXNativeC3
import ConLecheX86.F2.Compose.Supply.KnotC3LvlText
import ConLecheX86.F2.Prove.Kept.CtClosed
import ConLecheX86.F2.Prove.Kept.RuleBodyAtMeets
import ConLecheX86.F2.Prove.F7.InstRevPolicyClose
import ConLecheX86.F2.Prove.F5c.CtyAtText
import ConLecheX86.Hand.Lx.EnvFindPText
import ConLecheX86.F2.Prove.Kept.RulePutText
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Compose.Supply.PartWalkText
import ConLecheX86.F2.Compose.Supply.ZeroWordsText
import ConLecheX86.F2.Prove.Kept.CtGetText

open Kraken.X64

section L57MSec

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.Kept.RBA (RbaArgs RbaPost rbaC RbaMem RbaPre RbaCallees ruleNewT)
open ConLecheX86.F2.Compose.Bridge
open ConLecheX86.F2.Compose.Bridge.L57 (RhsDec pos_of_live ilp_grows memos_putRule keptNew)
open ConLecheX86.F2.Compose.Supply.KnotC3IotaFlat.L57x (lvOK_of_view compute_run rulePutS_store ruleNewT_base ruleNewT_len)

namespace ConLecheX86.F2.Compose.Supply.KnotC3IotaFlat.L57M

variable [XHost]

theorem ruleBodyAtK_meetsM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {nd : Nat} (hnd : 64 ≤ nd) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.rule_body_at k)
    (cal : ∀ st0 vi0, RbaCallees (freshT (dwT (wTg vi0)) st0))
    (hD : ∀ fe (x : KImg (KW M L)) σ, KRep (KW M L) fe x σ → DeclWordOK2 σ.store x.img.us)
    (hR : ∀ fe (x : KImg (KW M L)) σ, KRep (KW M L) fe x σ → ∀ (c : Handle) (cv : CValH) (mI rP : Nat) (isK : Bool)
      (rules : List RecRuleH), fe.findV σ.store c = some (.recInfo cv mI rP isK rules) →
      ∀ rl ∈ rules, (σ.store.decodeE rl.rhs).isSome = true) :
    (ruleBodyAtK (WholeM.wholeKView M L) nd).Meets 0 (Kraken.Labels.label! "rule_body_at") :=
  ruleBodyAtK_of_nativeM M L hnd hD hR fun st0 vi0 =>
    ConLecheX86.F2.Prove.Kept.RBA.rule_body_at_meets_f2 hk (cal st0 vi0)

theorem ruleBodyAtK_meets_viewM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {nd : Nat} (hnd : 64 ≤ nd) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.rule_body_at k)
    (cal : ∀ st0 vi0, RbaCallees (freshT (dwT (wTg vi0)) st0)) :
    (ruleBodyAtK (WholeM.wholeKView M L) nd).Meets 0 (Kraken.Labels.label! "rule_body_at") :=
  ruleBodyAtK_meetsM M L hnd hk cal (hD_of_krepM M L) (hR_of_krepM M L)

end ConLecheX86.F2.Compose.Supply.KnotC3IotaFlat.L57M

end L57MSec

section Tail

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Compose.Bridge (freshT dwT wTg genPartG wTg_keep dwT_keep mkVC_dw mkVC_fresh dw_internE)
open ConLecheX86.F2.Prove.F7 (cacheWords2)
open ConLecheX86.F2.Compose.Supply.KnotC3Lvl (lvlSubstC_fdw ilpC_dw_c3 lvlSubstK_whole
  instLPK_whole)

namespace ConLecheX86.F2.Compose.Supply.KnotC3IotaFlat

variable [XHost]
open ConLecheX86.Compose (HostOf)

abbrev RO : Program := ConLecheX86.Text.Version30.rodata

/-- **`iota_rec`'s seven rank-free callees at every map and views, at the need 65536**, with no hypothesis. -/
theorem iotaFlat_c3 [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views) :
    ∃ nd, nd ≤ 65536 ∧
      ConLecheX86.F2.Compose.Knot.PlugIR.IotaFlat (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) nd := by
  obtain ⟨_, p_ct⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_const_ty_at
  obtain ⟨_, p_ef⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_env_find
  obtain ⟨_, p_cg⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_ctty_get
  obtain ⟨_, p_vg⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_ctval_get
  obtain ⟨_, p_cp⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_ctty_put
  obtain ⟨_, p_vp⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_ctval_put
  obtain ⟨_, p_kf⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_kr_fresh
  obtain ⟨_, p_rw⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_res_walk
  obtain ⟨_, p_ilp⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_inst_lparams
  obtain ⟨_, p_ap⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, p_la⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, p_pi⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, p_so⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_sort
  obtain ⟨_, p_co⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_const
  obtain ⟨_, p_fv⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_fvar
  obtain ⟨_, p_le⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, p_pr⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, p_ll⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_llist
  obtain ⟨_, p_wr⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  obtain ⟨_, p_gf⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  obtain ⟨_, p_su⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_lvl_subst
  obtain ⟨_, p_ls⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lsucc
  obtain ⟨_, p_lm⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lmax
  obtain ⟨_, p_li⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_limax
  obtain ⟨_, p_im⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  obtain ⟨_, p_bv⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, p_is⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_inst_spine
  obtain ⟨_, p_rba⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_rule_body_at
  obtain ⟨_, p_rg⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_rule_get
  obtain ⟨_, p_rp⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_rule_put
  obtain ⟨_, p_rs⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_rule_spare
  obtain ⟨_, p_lp⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lparam
  have hgf0 := ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 p_gf
  have m_app := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 p_ap
  have m_swk := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_swk_meets_f2 p_ap
  have m_new := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_new_meets_f2 p_ap
  have m_lam := ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets p_la
  have m_pi := ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets p_pi
  have m_sort := ConLecheX86.F2.Prove.Store.GenMk.st_mk_sort_meets_f2 p_so hgf0
  have m_const := ConLecheX86.F2.Prove.Store.GenMk.st_mk_const_meets_f2 p_co hgf0
  have m_fvar := ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_f2 p_fv hgf0
  have m_let := ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 p_le
  have m_proj := ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 p_pr
  have m_llist := ConLecheX86.F2.Prove.Store.MkLList.st_mk_llist_meets_f2 p_ll
  have m_wrap := ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn p_wr
  have m_ls := ConLecheX86.F2.Prove.Store.MkLSucc.st_mk_lsucc_meets p_ls hgf0
  have m_lm := ConLecheX86.F2.Prove.Store.MkLMax.st_mk_lmax_meets p_lm hgf0
  have m_li := ConLecheX86.F2.Prove.Store.MkLIMax.st_mk_limax_meets p_li hgf0
  have hrbc : ∀ st0 vi0, ConLecheX86.F2.Prove.Kept.RBA.RbaCallees (freshT (dwT (wTg vi0)) st0) := fun st0 vi0 =>
    { get := ConLecheX86.F2.Prove.Kept.RuleGet.rule_get_meets_f2 p_rg p_rs
      put := ConLecheX86.F2.Prove.Kept.rule_put_meets_f2 p_rp p_rs
      find := ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets p_ef
      ilp := ConLecheX86.F2.Prove.F5c.ILPGo.inst_lparams_meets (dm := 0) p_ilp
        (ConLecheX86.F2.Compose.Supply.KnotC3Lvl.Rba.f5cCallees_fdw_of (genPartG vi0) (wTg_keep vi0) st0 m_app m_swk m_new m_lam m_pi m_sort m_const m_fvar m_let
          m_proj m_llist m_wrap (lvlSubstC_fdw (genPartG vi0) st0 p_su m_ls m_lm m_li)
          (fun {_} G {_} h {_} hs => ConLecheX86.F2.Compose.Bridge.B11.mkLListVC_of_native G h hs)
          (by unfold ConLecheX86.Prove.F7.cStackSlack; lia)) }
  have hrange : (ConLecheX86.F2.Prove.F7.instRevRangeK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      65536).Meets 0 (Kraken.Labels.label! "inst_rev_range_m") :=
    ConLecheX86.F2.Compose.Supply.KnotC3Wc.RangeMap.instRevRangeK_of_rangeCM M V.WL
      (fun st0 i0 g dd => ConLecheX86.F2.Compose.Supply.StepWalk.rangeM_wk p_im p_ap p_la p_pi p_bv p_le p_pr p_wr
        i0 st0 g dd)
      65536 (by decide) ConLecheX86.F2.Compose.Supply.StepWalk.dm16_slack
  have hi1 : (ConLecheX86.F2.Prove.F7.inst1K (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) 32).Meets 0
      (Kraken.Labels.label! "inst1_m") :=
    ConLecheX86.F2.Compose.Supply.KnotC3Wc.Inst1Map.inst1K_of_native_plainM hM V.WL
      (ConLecheX86.F2.Compose.Supply.KnotC3Wc.Inst1Map.declWords_wholeM M V.WL) (nd := 32) (by decide)
      ConLecheX86.F2.Compose.Supply.StepWalk.dm16_slack1
      (fun st0 vi0 g dd => ConLecheX86.F2.Compose.Supply.StepWalk.inst1M_wk p_im p_ap p_la p_pi p_bv p_le p_pr p_wr
        vi0 st0 g dd)
  refine ⟨65536, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    exact ConLecheX86.F2.Prove.F5c.Lift.CtyM.LX.ctyKX_plain_dwM M V.WL (fun i0 =>
      ConLecheX86.F2.Prove.F5c.CtAt.const_ty_at_meets p_ct
        ⟨ConLecheX86.F2.Prove.Kept.kr_ctty_get_meets_f2 p_cg, ConLecheX86.F2.Prove.Kept.kr_ctval_get_meets_f2 p_vg,
          ConLecheX86.Hand.Lx.EnvFindP.env_find_meets_p p_ef,
          ConLecheX86.F2.Compose.Supply.ILPXNativeC3.ilpx_native_c3 i0,
          ConLecheX86.F2.Prove.Kept.CtPut.kr_ctty_put_meets_f2 p_cp p_kf p_rw,
          ConLecheX86.F2.Prove.Kept.CtPut.kr_ctval_put_meets_f2 p_vp p_kf p_rw⟩
        (fun R hwf h => ConLecheX86.Hand.Lx.LxOK.res R hwf h))
  ·
    exact instLPK_whole M V.WL (by decide)
  ·
    exact hrange
  ·
    exact ConLecheX86.F2.Prove.F7.IotaB.ISpine.inst_spine_meets_closed
      (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) p_is (ndr := 65536) (nd1 := 32) (by decide)
      (by decide) hrange hi1
  ·
    exact lvlSubstK_whole M V.WL (by decide)
  ·
    exact L57M.ruleBodyAtK_meets_viewM M V.WL (by decide) p_rba hrbc
  ·
    exact ConLecheX86.F2.Compose.Bridge.L56M.mkLParamRKM_of_mkLParamC M V.WL
      (ConLecheX86.F2.Prove.Store.MkLParam.st_mk_lparam_meets_full p_lp p_gf) 65536

/-- The theorem's type at every map (the task's statement, checked by the elaborator). -/
theorem iotaFlat_c3_all [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata] :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb → ∀ V : ConLecheX86.F2.Compose.Views,
      ∃ nd, nd ≤ 65536 ∧
        ConLecheX86.F2.Compose.Knot.PlugIR.IotaFlat (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) nd :=
  fun M _ hM V => iotaFlat_c3 M hM V

end ConLecheX86.F2.Compose.Supply.KnotC3IotaFlat

end Tail
