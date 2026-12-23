import ConLecheX86Text.Version14
import ConLecheX86.Hand.Compose.Placed3.GenVarLs
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.Compose.Supply.PartFields
import ConLecheX86.F2.Compose.CutTieC3
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Prove.F5c.CalleesC
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.View.Whole

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.PartC3

structure Callees : Prop where
  calleesDwT_of_texts : ∀ [XHost]
    {kap kla kpi kso kco kfv kle kpr kll kwr kgf kgv ksu kls klm kli : Nat},
    XInfixAt ConLecheX86.Text.Version14.fn.st_mk_app kap →
    XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lam kla →
    XInfixAt ConLecheX86.Text.Version14.fn.st_mk_pi kpi →
    XInfixAt ConLecheX86.Text.Version14.fn.st_mk_sort kso →
    XInfixAt ConLecheX86.Text.Version14.fn.st_mk_const kco →
    XInfixAt ConLecheX86.Text.Version14.fn.st_mk_fvar kfv →
    XInfixAt ConLecheX86.Text.Version14.fn.st_mk_let kle →
    XInfixAt ConLecheX86.Text.Version14.fn.st_mk_proj kpr →
    XInfixAt ConLecheX86.Text.Version14.fn.st_mk_llist kll →
    XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kwr →
    XInfixAt ConLecheX86.Text.Version14.fn.st_gen_fix kgf →
    XInfixAt ConLecheX86.Text.Version14.fn.st_gen_var_ls kgv →
    XInfixAt ConLecheX86.Text.Version14.fn.lvl_subst ksu →
    XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lsucc kls →
    XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lmax klm →
    XInfixAt ConLecheX86.Text.Version14.fn.st_mk_limax kli →
    ∀ i0, ConLecheX86.F2.Prove.F5c.Callees
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) 0
  inst_lparams_meets : ∀ [XHost] {V : ConLecheX86.Prove.Store.Tables2} {dm k : Nat},
    XInfixAt ConLecheX86.Text.Version14.fn.inst_lparams k → ConLecheX86.F2.Prove.F5c.Callees V dm →
    (ConLecheX86.F2.Prove.F5c.ilpC V).Meets 0 (Kraken.Labels.label! "inst_lparams")
  inst_lparams_go_meets : ∀ [XHost] {V : ConLecheX86.Prove.Store.Tables2} {dm k : Nat},
    XInfixAt ConLecheX86.Text.Version14.fn.inst_lparams k → ConLecheX86.F2.Prove.F5c.Callees V dm →
    (ConLecheX86.F2.Prove.F5c.ilpGoC V).Meets 0 (Kraken.Labels.label! "inst_lparams_go")
  ilpKW_of_native_dw : ∀ [XHost] {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    {nd : Nat}, 32 ≤ nd →
    (∀ i0, (ConLecheX86.F2.Prove.F5c.ilpC
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))).Meets 0
        (Kraken.Labels.label! "inst_lparams")) →
    (ConLecheX86.F2.Prove.F7.instLPK (ConLecheX86.F2.Prove.View.wholeKView L) nd).Meets 0
      (Kraken.Labels.label! "inst_lparams")
  instLPXK_of_native_plain_dw : ∀ [XHost] {L2 : ConLecheX86.Model.Lim2}
    (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
    T.V = ConLecheX86.F2.Prove.View.wholeKView Lw →
    ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {nd : Nat}, 32 ≤ nd →
    (∀ i0, (ConLecheX86.F2.Prove.F5c.ilpC
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))).Meets 0
        (Kraken.Labels.label! "inst_lparams")) →
    (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L nd).Meets 0 (Kraken.Labels.label! "inst_lparams")

variable (H : Callees)
include H

theorem ilp_callees_c3 {ro : Program} :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ro] (i0 : ConLecheX86.Prove.Store.StoreTImg),
      ConLecheX86.F2.Prove.F5c.Callees
        (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) 0 := by
  intro _ _ i0
  obtain ⟨_, p_ap⟩ := HostOf.placed (ro := ro)
    (F2.Compose.CutTieC3.InstRev3_st_mk_app_c3 ▸ F2.Compose.Placed3.inf3_st_mk_app)
  obtain ⟨_, p_la⟩ := HostOf.placed (ro := ro)
    (F2.Compose.CutTieC3.InstRev3_st_mk_lam_c3 ▸ F2.Compose.Placed3.inf3_st_mk_lam)
  obtain ⟨_, p_pi⟩ := HostOf.placed (ro := ro)
    (F2.Compose.CutTieC3.InstRev3_st_mk_pi_c3 ▸ F2.Compose.Placed3.inf3_st_mk_pi)
  obtain ⟨_, p_so⟩ := HostOf.placed (ro := ro)
    (F2.Compose.CutTieC3.F2GenD10_st_mk_sort_c3 ▸ F2.Compose.Placed3.inf3_st_mk_sort)
  obtain ⟨_, p_co⟩ := HostOf.placed (ro := ro)
    (F2.Compose.CutTieC3.F2GenD10_st_mk_const_c3 ▸ F2.Compose.Placed3.inf3_st_mk_const)
  obtain ⟨_, p_fv⟩ := HostOf.placed (ro := ro)
    (F2.Compose.CutTieC3.F2GenD10_st_mk_fvar_c3 ▸ F2.Compose.Placed3.inf3_st_mk_fvar)
  obtain ⟨_, p_le⟩ := HostOf.placed (ro := ro)
    (F2.Compose.CutTieC3.InstRev3_st_mk_let_c3 ▸ F2.Compose.Placed3.inf3_st_mk_let)
  obtain ⟨_, p_pr⟩ := HostOf.placed (ro := ro)
    (F2.Compose.CutTieC3.InstRev3_st_mk_proj_c3 ▸ F2.Compose.Placed3.inf3_st_mk_proj)
  obtain ⟨_, p_ll⟩ := HostOf.placed (ro := ro)
    (F2.Compose.CutTieC3.F1Fast1_st_mk_llist_c3 ▸ F2.Compose.Placed3.inf3_st_mk_llist)
  obtain ⟨_, p_wr⟩ := HostOf.placed (ro := ro)
    (F2.Compose.CutTieC3.InstRev3_walk_wrap_c3 ▸ F2.Compose.Placed3.inf3_walk_wrap)
  obtain ⟨_, p_gf⟩ := HostOf.placed (ro := ro)
    (F2.Compose.CutTieC3.F2GenD10_st_gen_fix_c3 ▸ F2.Compose.Placed3.inf3_st_gen_fix)
  obtain ⟨_, p_gv⟩ := HostOf.placed (ro := ro) ConLecheX86.Hand.Compose.Placed3.inf3_st_gen_var_ls
  obtain ⟨_, p_su⟩ := HostOf.placed (ro := ro)
    (F2.Compose.CutTieC3.Lvl1_lvl_subst_c3 ▸ F2.Compose.Placed3.inf3_lvl_subst)
  obtain ⟨_, p_ls⟩ := HostOf.placed (ro := ro)
    (F2.Compose.CutTieC3.Pa1_st_mk_lsucc_c3 ▸ F2.Compose.Placed3.inf3_st_mk_lsucc)
  obtain ⟨_, p_lm⟩ := HostOf.placed (ro := ro)
    (F2.Compose.CutTieC3.Pa1_st_mk_lmax_c3 ▸ F2.Compose.Placed3.inf3_st_mk_lmax)
  obtain ⟨_, p_li⟩ := HostOf.placed (ro := ro)
    (F2.Compose.CutTieC3.Pa1_st_mk_limax_c3 ▸ F2.Compose.Placed3.inf3_st_mk_limax)
  exact H.calleesDwT_of_texts p_ap p_la p_pi p_so p_co p_fv p_le p_pr p_ll p_wr
    p_gf p_gv p_su p_ls p_lm p_li i0

theorem inst_lparams_c3 {ro : Program} :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ro] (i0 : ConLecheX86.Prove.Store.StoreTImg),
      (ConLecheX86.F2.Prove.F5c.ilpC
        (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))).Meets 0
          (Kraken.Labels.label! "inst_lparams") := by
  intro _ _ i0
  obtain ⟨_, p_ilp⟩ := HostOf.placed (ro := ro)
    (F2.Compose.CutTieC3.G5c1_inst_lparams_c3 ▸ F2.Compose.Placed3.inf3_inst_lparams)
  exact H.inst_lparams_meets p_ilp (ilp_callees_c3 H (ro := ro) i0)

end ConLecheX86.F2.Compose.Closed.PartC3
