import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.Prove.F9.DeclIface
import ConLecheX86.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.Prove.F11.Blk.GlueCb
import ConLecheX86.Prove.F11.Drv.PassRec
import ConLecheX86.Prove.F11.Drv.TailLocal
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.ValueViewsM
import ConLecheX86.F2.Compose.Values.IndOutM
import ConLecheX86.F2.Compose.Values.SixMeetsInstM
import ConLecheX86.F2.Compose.Bridge.Alloc
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Compose.Bridge.KnotArmsM
import ConLecheX86.F2.Compose.Closed.ib_alloc
import ConLecheX86.F2.Compose.Closed.lps_eq
import ConLecheX86.F2.Compose.Closed.ib_member_counts
import ConLecheX86.F2.Compose.Closed.st_mk_lzero
import ConLecheX86.F2.Compose.Closed.G0C3
import ConLecheX86.F2.Compose.Closed.StripC3
import ConLecheX86.F2.Prove.Store.GenMk0Full2
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.ReadBlock2
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Compose.Values.IndAtM
import ConLecheX86.F2.Prove.F11.Drv.PassRec
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.Prove.F9.LpsHasText

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open X86WP (XHost XInfixAt)
open ConLecheX86 ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.Values.IndOutM (WM KnM)

namespace ConLecheX86.F2.Compose.Values.IndAtLeavesM

theorem rb_atM {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version26.code ro]
    (M : LMap) (V : ConLecheX86.F2.Compose.Views)
    (hCG : ∀ (_ : ConLecheX86.Text.F2.fn.ib_alloc <:+: ConLecheX86.Text.Version26.code)
        (_ : ConLecheX86.Text.F2.fn.ib_strip_pis <:+: ConLecheX86.Text.Version26.code)
        (σ : Type) [IndCtx σ] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_ctor_groups k →
        (ConLecheX86.F2.Prove.F11.Blk.ctorGroupsC σ).Meets 0 (Kraken.Labels.label! "ib_ctor_groups"))
    (hLK : ∀ (M : LMap) {L2 : Lim2} (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2)
        (T : ConLecheX86.F2.Prove.F11.TierI) (_ : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw)
        {nd : Nat} (_ : 48 ≤ nd),
        (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw)
          ConLecheX86.Prove.F7.fuelTop).Meets 0 (Kraken.Labels.label! "lvl_equiv") →
        (ConLecheX86.F2.Prove.F11.lvlEquivK T nd).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (hLT : ∀ (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
        {ke ks kl ksu kls klm kli klz kg kp kgf : Nat},
        XInfixAt ConLecheX86.Text.Version26.fn.lvl_equiv ke → XInfixAt ConLecheX86.Text.F2.fn.lvl_simplify ks →
        XInfixAt ConLecheX86.F2.Prove.Lvl.Leq.leqText kl → XInfixAt ConLecheX86.Text.Version26.fn.lvl_subst_m ksu →
        XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lsucc kls → XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lmax klm →
        XInfixAt ConLecheX86.Text.Version26.fn.st_mk_limax kli → XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lzero klz →
        XInfixAt ConLecheX86.Text.F2.fn.leqv_get kg → XInfixAt ConLecheX86.Text.F2.fn.leqv_put kp →
        XInfixAt ConLecheX86.Text.Version26.fn.st_gen_fix kgf → ∀ m : Nat,
        (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) m).Meets 0
          (Kraken.Labels.label! "lvl_equiv"))
    (hPL : ∀ (M : LMap) (V : ConLecheX86.F2.Compose.Views) (nd : Nat), 24 ≤ nd →
        (ConLecheX86.F2.Prove.F11.Leaf.paramLevelsG (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_param_levels")) :
    (ConLecheX86.F2.Prove.F11.Blk.readBlockIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 3984).Meets 0
      (Kraken.Labels.label! "ib_read_block") := by
  have P_sp := ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_strip_pis
  have P_al := ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_alloc
  have P_gf := ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_gen_fix
  obtain ⟨_, h_rb⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11Blk1_ib_read_block
  obtain ⟨_, h_al⟩ := HostOf.placed (ro := ro) P_al
  obtain ⟨_, h_mc⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11Blk1_ib_member_counts
  obtain ⟨_, h_le⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Lps_lps_eq
  obtain ⟨_, h_lh⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Lps_lps_has
  obtain ⟨_, h_cg⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11Blk1_ib_ctor_groups
  obtain ⟨_, h_lz⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lzero
  obtain ⟨_, h_an⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_nanon
  obtain ⟨_, h_gf⟩ := HostOf.placed (ro := ro) P_gf
  obtain ⟨_, p_eqv⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Lvl1_lvl_equiv
  obtain ⟨_, p_simp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Lvl1_lvl_simplify
  obtain ⟨_, p_leq⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Lvl1_lvl_leq
  obtain ⟨_, p_su⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_lvl_subst_m
  obtain ⟨_, p_ls⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lsucc
  obtain ⟨_, p_lm⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lmax
  obtain ⟨_, p_li⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_limax
  obtain ⟨_, p_lz⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lzero
  obtain ⟨_, p_get⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F8BMemo1_leqv_get
  obtain ⟨_, p_put⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F8BMemo1_leqv_put
  obtain ⟨_, p_gf⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_gen_fix
  letI : IndCtx RState := (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
  exact ConLecheX86.F2.Prove.F11.Blk.RbFinal.ib_read_block_meets (ConLecheX86.F2.Compose.TierM.tierOfMR M V) h_rb
    (by omega)
    (ConLecheX86.F2.Compose.Bridge.allocIC_of_ibAllocC _ 3984 (ConLecheX86.F2.Compose.Closed.ib_alloc_closed h_al))
    (ConLecheX86.F2.Compose.Closed.G0C3.ib_rec_target_closed_c3 (ro := ro) RState)
    (ConLecheX86.F2.Compose.Closed.ib_member_counts_closed RState h_mc)
    (ConLecheX86.F2.Compose.Closed.lps_eq_closed h_le)
    (ConLecheX86.Prove.F9.LpsHas.lps_has_meets
      (show XInfixAt ConLecheX86.Text.Lps.fn.lps_has _ from h_lh))
    (ConLecheX86.F2.Compose.Closed.StripC3.ib_strip_pis_body_closed_c3 (ro := ro) RState)
    (ConLecheX86.F2.Compose.Bridge.MakerKM.mkLZeroK_of_mkLZeroCM M V.WL _ rfl 3984 (Nat.zero_le _)
      (ConLecheX86.F2.Compose.Closed.st_mk_lzero_closed (ro := ro) P_gf h_lz))
    (hLK M V.WL _ rfl (by omega)
      (hLT M V.WL p_eqv p_simp p_leq p_su p_ls p_lm p_li p_lz p_get p_put p_gf _))
    (hPL M V 3984 (by omega))
    (hCG P_al P_sp RState h_cg)
    (ConLecheX86.F2.Compose.Bridge.MakerKM.mkNAnonI_of_mkNAnonCM M V.WL _ rfl
      (α := ConLecheX86.Prove.F11.Leaf.U0) ConLecheX86.F2.Prove.F11.Blk.resNm
      (fun _ _ _ h1 h2 => ⟨h1, h2⟩) 3984 (Nat.zero_le _)
      (ConLecheX86.F2.Prove.F10.Mk0.st_mk_nanon_meets_full_f2 h_an h_gf))

theorem inst_atM {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version26.code ro]
    (M : LMap) {ℓ : Nat} (hM : M.Is ℓ) (V : ConLecheX86.F2.Compose.Views)
    (hEdge : (∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version26.fn.ovl_push k →
        ConLecheX86.F2.Prove.Env.ovlPushC.Meets 0 (Kraken.Labels.label! "ovl_push")) →
      ∀ {k k_op : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_install k →
      XInfixAt ConLecheX86.Text.Version26.fn.ovl_push k_op →
      (ConLecheX86.F2.Prove.F11.G2.allocIC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO) 3904).Meets 0
          (Kraken.Labels.label! "ib_alloc") →
      (ConLecheX86.F2.Prove.F11.G2.isRecC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO)).Meets 0
          (Kraken.Labels.label! "ib_is_rec") →
      (ConLecheX86.F2.Prove.F11.G2.capsC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO)
          ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView 3904).Meets 0 (Kraken.Labels.label! "ib_caps_at") →
      (ConLecheX86.F2.Prove.F11.Tbl.recFireC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO) 3904).Meets 0
          (Kraken.Labels.label! "ib_rec_fire") →
      (ConLecheX86.F2.Prove.F11.Blk.crecMakeGIC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO 3904).Meets 0 (Kraken.Labels.label! "ib_crec_make") →
      (ConLecheX86.F2.Prove.F11.Blk.installIC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO)
          ConLecheX86.Prove.F11.Blk.CR0 ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView 4064).Meets 0
        (Kraken.Labels.label! "ib_install"))
    (hIR : (ConLecheX86.F2.Prove.F11.G2.isRecC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO)).Meets 0
          (Kraken.Labels.label! "ib_is_rec"))
    (hCA : (ConLecheX86.F2.Prove.F11.G2.capsC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO)
          ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView 3904).Meets 0 (Kraken.Labels.label! "ib_caps_at"))
    (hRF : (ConLecheX86.F2.Prove.F11.Tbl.recFireC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO) 3904).Meets 0
          (Kraken.Labels.label! "ib_rec_fire"))
    (hCM : (ConLecheX86.F2.Prove.F11.Blk.crecMakeGIC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO 3904).Meets 0 (Kraken.Labels.label! "ib_crec_make")) :
    (ConLecheX86.F2.Prove.F11.Blk.installIC
        (ConLecheX86.F2.Prove.F11.Drv.tierE (WM M V) (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO)
        ConLecheX86.Prove.F11.Blk.CR0 ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView 4064).Meets 0
      (Kraken.Labels.label! "ib_install") := by
  exact ConLecheX86.F2.Compose.Values.SixMeetsM.inst_meets_cM (ro := ro) M hM V (KnM V.L2)
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO
    hEdge hIR hCA hRF hCM

theorem ind_atM' [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (M : LMap) {Lw : Nat} (hM : M.Is Lw) (n : Nat)
    (hIA : ∀ (M : LMap) {Lw : Nat} (hM : M.Is Lw) (n : Nat),
      (ConLecheX86.F2.Prove.F11.Blk.readBlockIC
        (ConLecheX86.F2.Prove.F11.Drv.tierE (WM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)) (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO) 3984).Meets 0
      (Kraken.Labels.label! "ib_read_block") →
      (ConLecheX86.F2.Prove.F11.Drv.cbIC (WM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)) (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO
        ConLecheX86.Prove.F11.Drv.TabsQV ConLecheX86.Prove.F11.Blk.GlueCb.bkW
        ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView
        (ConLecheX86.F2.Prove.F11.Drv.PassPS ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView) 4000).Meets 0
      (Kraken.Labels.label! "ib_check_block") →
      (ConLecheX86.F2.Prove.F11.Blk.installIC
        (ConLecheX86.F2.Prove.F11.Drv.tierE (WM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)) (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO)
        ConLecheX86.Prove.F11.Blk.CR0 ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView 4064).Meets 0
      (Kraken.Labels.label! "ib_install") →
      (ConLecheX86.F2.Prove.F11.Blk.installPrefixIC (WM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)) (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO
        4064).Meets 0
      (Kraken.Labels.label! "ib_install_prefix") →
      (ConLecheX86.Prove.F9.Decl.kindC
        (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M (ConLecheX86.F2.Compose.ValueM.outerAt (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2 M Lw)
          (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).LR).toIface (some 6)).Meets 0
      (Kraken.Labels.label! "ib_check_ind_decl"))
    (hCG : ∀ (_ : ConLecheX86.Text.F2.fn.ib_alloc <:+: ConLecheX86.Text.Version26.code)
        (_ : ConLecheX86.Text.F2.fn.ib_strip_pis <:+: ConLecheX86.Text.Version26.code)
        (σ : Type) [IndCtx σ] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_ctor_groups k →
        (ConLecheX86.F2.Prove.F11.Blk.ctorGroupsC σ).Meets 0 (Kraken.Labels.label! "ib_ctor_groups"))
    (hLK : ∀ (M : LMap) {L2 : Lim2} (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2)
        (T : ConLecheX86.F2.Prove.F11.TierI) (_ : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw)
        {nd : Nat} (_ : 48 ≤ nd),
        (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw)
          ConLecheX86.Prove.F7.fuelTop).Meets 0 (Kraken.Labels.label! "lvl_equiv") →
        (ConLecheX86.F2.Prove.F11.lvlEquivK T nd).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (hLT : ∀ (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
        {ke ks kl ksu kls klm kli klz kg kp kgf : Nat},
        XInfixAt ConLecheX86.Text.Version26.fn.lvl_equiv ke → XInfixAt ConLecheX86.Text.F2.fn.lvl_simplify ks →
        XInfixAt ConLecheX86.F2.Prove.Lvl.Leq.leqText kl → XInfixAt ConLecheX86.Text.Version26.fn.lvl_subst_m ksu →
        XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lsucc kls → XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lmax klm →
        XInfixAt ConLecheX86.Text.Version26.fn.st_mk_limax kli → XInfixAt ConLecheX86.Text.Version26.fn.st_mk_lzero klz →
        XInfixAt ConLecheX86.Text.F2.fn.leqv_get kg → XInfixAt ConLecheX86.Text.F2.fn.leqv_put kp →
        XInfixAt ConLecheX86.Text.Version26.fn.st_gen_fix kgf → ∀ m : Nat,
        (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) m).Meets 0
          (Kraken.Labels.label! "lvl_equiv"))
    (hPL : ∀ (M : LMap) (V : ConLecheX86.F2.Compose.Views) (nd : Nat), 24 ≤ nd →
        (ConLecheX86.F2.Prove.F11.Leaf.paramLevelsG (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_param_levels"))
    (hEdge : (∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version26.fn.ovl_push k →
        ConLecheX86.F2.Prove.Env.ovlPushC.Meets 0 (Kraken.Labels.label! "ovl_push")) →
      ∀ {k k_op : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_install k →
      XInfixAt ConLecheX86.Text.Version26.fn.ovl_push k_op →
      (ConLecheX86.F2.Prove.F11.G2.allocIC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL) (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO) 3904).Meets 0
          (Kraken.Labels.label! "ib_alloc") →
      (ConLecheX86.F2.Prove.F11.G2.isRecC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL) (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO)).Meets 0
          (Kraken.Labels.label! "ib_is_rec") →
      (ConLecheX86.F2.Prove.F11.G2.capsC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL) (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO)
          ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView 3904).Meets 0 (Kraken.Labels.label! "ib_caps_at") →
      (ConLecheX86.F2.Prove.F11.Tbl.recFireC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL) (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO) 3904).Meets 0
          (Kraken.Labels.label! "ib_rec_fire") →
      (ConLecheX86.F2.Prove.F11.Blk.crecMakeGIC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL)
        (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO 3904).Meets 0 (Kraken.Labels.label! "ib_crec_make") →
      (ConLecheX86.F2.Prove.F11.Blk.installIC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL) (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO)
          ConLecheX86.Prove.F11.Blk.CR0 ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView 4064).Meets 0
        (Kraken.Labels.label! "ib_install"))
    (hIR : (ConLecheX86.F2.Prove.F11.G2.isRecC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL) (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO)).Meets 0
          (Kraken.Labels.label! "ib_is_rec"))
    (hCA : (ConLecheX86.F2.Prove.F11.G2.capsC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL) (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO)
          ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView 3904).Meets 0 (Kraken.Labels.label! "ib_caps_at"))
    (hRF : (ConLecheX86.F2.Prove.F11.Tbl.recFireC (ConLecheX86.F2.Prove.F11.Blk.envTier
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL) (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO) 3904).Meets 0
          (Kraken.Labels.label! "ib_rec_fire"))
    (hCM : (ConLecheX86.F2.Prove.F11.Blk.crecMakeGIC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL)
        (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO 3904).Meets 0 (Kraken.Labels.label! "ib_crec_make"))
    (h_cb : (ConLecheX86.F2.Prove.F11.Drv.cbIC (WM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)) (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO
        ConLecheX86.Prove.F11.Drv.TabsQV ConLecheX86.Prove.F11.Blk.GlueCb.bkW
        ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView
        (ConLecheX86.F2.Prove.F11.Drv.PassPS ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView) 4000).Meets 0
      (Kraken.Labels.label! "ib_check_block"))
    (h_ip : (ConLecheX86.F2.Prove.F11.Blk.installPrefixIC (WM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)) (KnM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).cells_noRO
        4064).Meets 0
      (Kraken.Labels.label! "ib_install_prefix")) :
    (ConLecheX86.Prove.F9.Decl.kindC
        (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M (ConLecheX86.F2.Compose.ValueM.outerAt (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2 M Lw)
          (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).LR).toIface (some 6)).Meets 0
      (Kraken.Labels.label! "ib_check_ind_decl") :=
  hIA M hM n
    (rb_atM (ro := ConLecheX86.Text.Version26.rodata) M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n) hCG hLK hLT hPL) h_cb
    (inst_atM (ro := ConLecheX86.Text.Version26.rodata) M hM (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n) hEdge hIR hCA hRF hCM) h_ip

end ConLecheX86.F2.Compose.Values.IndAtLeavesM
