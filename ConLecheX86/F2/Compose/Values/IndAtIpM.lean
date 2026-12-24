import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Values.IndOutM
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Compose.Placed3C16.Part1
import ConLecheX86.F2.Compose.Placed3C16.Part2
import ConLecheX86.F2.Compose.Placed3C16.Part3
import ConLecheX86.F2.Compose.ValueViewsM
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.F2.Prove.F11.Drv.PassSpecE
import ConLecheX86.Prove.F9.DeclIface
import ConLecheX86.Prove.F11.Blk.GlueCb
import ConLecheX86.Prove.F11.Drv.TailLocal
import ConLecheX86.Prove.F11.Drv.PassRecG
import ConLecheX86.Prove.F11.Drv.PassRec
import ConLecheX86.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.F2.Compose.Placed3.Tied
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
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.ReadBlock2
import ConLecheX86.Prove.F11.Drv.PassPSReduce
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Compose.Bridge.PinLawsM
import ConLecheX86.F2.Prove.Env.OvlPopTo
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.F11.G0.NameNodup
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Drv.PassRec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockDone
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.F2.Compose.ValueViewsMText

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.F2.Compose.Values.IndAtIpM

open ConLecheX86.Model ConLecheX86.Model.Ind
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.Values.IndOutM (WM KnM)

theorem ip_atM {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) (V : Views)
    (ib_install_prefix_closed_of : ∀ [XHost]
      (_f_env_install_block : ∀ {k : Nat},
        XInfixAt ConLecheX86.Text.F2.fn.env_install_block k →
        ConLecheX86.F2.Prove.Env.InstallBlock.blockC.Meets 16
          (Kraken.Labels.label! "env_install_block"))
      (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, X86WP.Heap.SepProp.NoRO
        (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (_Bg : ConLecheX86.F2.Prove.F11.Blk.InstBridge W) (nd nc : Nat) (_hnc : 64 + nc ≤ nd)
      {k k_cm k_eb : Nat}
      (_hk : XInfixAt ConLecheX86.Text.F2.fn.ib_install_prefix k)
      (_p_ib_crec_make : XInfixAt ConLecheX86.Text.F2.fn.ib_crec_make k_cm)
      (_p_env_install_block : XInfixAt ConLecheX86.Text.F2.fn.env_install_block k_eb)
      (_hPT : (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN
          (ConLecheX86.F2.Prove.F11.Blk.envTier W K I hI hN) nc).Meets 0
        (Kraken.Labels.label! "ovl_pop_to")),
      (ConLecheX86.F2.Prove.F11.Blk.installPrefixIC W K I hI hN nd).Meets 0
        (Kraken.Labels.label! "ib_install_prefix"))
    (env_install_block_closed : ∀ [XHost] {code ro : Program} [HostOf code ro]
      (_P_env_lit_res : ConLecheX86.Text.Version37.fn.env_lit_res <:+: code) {k : Nat}
      (_hk : XInfixAt ConLecheX86.Text.F2.fn.env_install_block k),
      ConLecheX86.F2.Prove.Env.InstallBlock.blockC.Meets 16 (Kraken.Labels.label! "env_install_block"))
    (instBridgeWholeM_closed : ∀ (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2),
      ConLecheX86.F2.Prove.F11.Blk.InstBridge (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
    (ovlPopToN_meets_tierOfM : ∀ [XHost] (M : LMap) (V : Views) (nd : Nat) {k ke : Nat}
      (_hk : XInfixAt ConLecheX86.Text.Version37.fn.ovl_pop_to k) (_he : XInfixAt ConLecheX86.Text.Version37.fn.x2_ends ke),
      (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "ovl_pop_to")) :
    (ConLecheX86.F2.Prove.F11.Blk.installPrefixIC (WM M V) (KnM V.L2)
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO 4064).Meets 0
      (Kraken.Labels.label! "ib_install_prefix") := by
  obtain ⟨_, h_ip⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3C16.inf3_ib_install_prefix
  obtain ⟨_, h_cm⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3C16.inf3_ib_crec_make
  obtain ⟨_, h_eb⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3C16.inf3_env_install_block
  obtain ⟨_, h_pt⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3C16.inf3_ovl_pop_to
  obtain ⟨_, h_xe⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_x2_ends
  exact ib_install_prefix_closed_of
    (fun hk => env_install_block_closed (ro := ro) ConLecheX86.F2.Compose.Placed3C16.inf3_env_lit_res hk)
    (WM M V) (KnM V.L2) (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO
    (instBridgeWholeM_closed M V.WL) 4064 4000 (by lia)
    h_ip h_cm h_eb
    (ovlPopToN_meets_tierOfM M V 4000 h_pt h_xe)

abbrev HPrefixClosedOf : Prop := ∀ [XHost]
      (_f_env_install_block : ∀ {k : Nat},
        XInfixAt ConLecheX86.Text.F2.fn.env_install_block k →
        ConLecheX86.F2.Prove.Env.InstallBlock.blockC.Meets 16
          (Kraken.Labels.label! "env_install_block"))
      (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, X86WP.Heap.SepProp.NoRO
        (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (_Bg : ConLecheX86.F2.Prove.F11.Blk.InstBridge W) (nd nc : Nat) (_hnc : 64 + nc ≤ nd)
      {k k_cm k_eb : Nat}
      (_hk : XInfixAt ConLecheX86.Text.F2.fn.ib_install_prefix k)
      (_p_ib_crec_make : XInfixAt ConLecheX86.Text.F2.fn.ib_crec_make k_cm)
      (_p_env_install_block : XInfixAt ConLecheX86.Text.F2.fn.env_install_block k_eb)
      (_hPT : (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN
          (ConLecheX86.F2.Prove.F11.Blk.envTier W K I hI hN) nc).Meets 0
        (Kraken.Labels.label! "ovl_pop_to")),
      (ConLecheX86.F2.Prove.F11.Blk.installPrefixIC W K I hI hN nd).Meets 0
        (Kraken.Labels.label! "ib_install_prefix")

abbrev HEnvInstallBlockClosed : Prop := ∀ [XHost] {code ro : Program} [HostOf code ro]
      (_P_env_lit_res : ConLecheX86.Text.Version37.fn.env_lit_res <:+: code) {k : Nat}
      (_hk : XInfixAt ConLecheX86.Text.F2.fn.env_install_block k),
      ConLecheX86.F2.Prove.Env.InstallBlock.blockC.Meets 16 (Kraken.Labels.label! "env_install_block")

abbrev HInstBridgeWholeMClosed [XHost] : Type :=
  ∀ (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2),
      ConLecheX86.F2.Prove.F11.Blk.InstBridge (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)

abbrev HOvlPopToNMeetsTierOfM : Prop := ∀ [XHost] (M : LMap) (V : Views) (nd : Nat) {k ke : Nat}
      (_hk : XInfixAt ConLecheX86.Text.Version37.fn.ovl_pop_to k) (_he : XInfixAt ConLecheX86.Text.Version37.fn.x2_ends ke),
      (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "ovl_pop_to")

end ConLecheX86.F2.Compose.Values.IndAtIpM

namespace ConLecheX86.F2.Compose.Values.IndAtIpM

section CopyIndAt
set_option linter.unusedVariables false
open X86WP (XHost XInfixAt)
open ConLecheX86 ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.Values.IndOutM (WM KnM)

abbrev HIndAtM' : Prop :=
  ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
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
    (hCG : ∀ (_ : ConLecheX86.Text.F2.fn.ib_alloc <:+: ConLecheX86.Text.Version37.code)
        (_ : ConLecheX86.Text.F2.fn.ib_strip_pis <:+: ConLecheX86.Text.Version37.code)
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
        XInfixAt ConLecheX86.Text.Version37.fn.lvl_equiv ke → XInfixAt ConLecheX86.Text.F2.fn.lvl_simplify ks →
        XInfixAt ConLecheX86.F2.Prove.Lvl.Leq.leqText kl → XInfixAt ConLecheX86.Text.Version37.fn.lvl_subst_m ksu →
        XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lsucc kls → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lmax klm →
        XInfixAt ConLecheX86.Text.Version37.fn.st_mk_limax kli → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lzero klz →
        XInfixAt ConLecheX86.Text.F2.fn.leqv_get kg → XInfixAt ConLecheX86.Text.F2.fn.leqv_put kp →
        XInfixAt ConLecheX86.Text.Version37.fn.st_gen_fix kgf → ∀ m : Nat,
        (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) m).Meets 0
          (Kraken.Labels.label! "lvl_equiv"))
    (hPL : ∀ (M : LMap) (V : ConLecheX86.F2.Compose.Views) (nd : Nat), 24 ≤ nd →
        (ConLecheX86.F2.Prove.F11.Leaf.paramLevelsG (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_param_levels"))
    (hEdge : (∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.ovl_push k →
        ConLecheX86.F2.Prove.Env.ovlPushC.Meets 0 (Kraken.Labels.label! "ovl_push")) →
      ∀ {k k_op : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_install k →
      XInfixAt ConLecheX86.Text.Version37.fn.ovl_push k_op →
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
      (Kraken.Labels.label! "ib_install_prefix")),
    (ConLecheX86.Prove.F9.Decl.kindC
        (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M (ConLecheX86.F2.Compose.ValueM.outerAt (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2 M Lw)
          (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).LR).toIface (some 6)).Meets 0
      (Kraken.Labels.label! "ib_check_ind_decl")

end CopyIndAt

section CopyCb
set_option linter.unusedVariables false
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Prove.F11.Drv (BlockRel TabsQV PassRecG TailPL)
open ConLecheX86.F2.Compose.Values.IndOutM (WM KnM)

local notation "FAv" => ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView
local notation "TM" => ConLecheX86.F2.Compose.TierM.tierOfMR

abbrev HCbAtM : Prop :=
  ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (f_ib_reduce_members : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.ib_reduce_members k → ∀ (nd na nc nw ns np nq : Nat),
      (na ≤ nd ∧ nc ≤ nd ∧ nw ≤ nd ∧ nq ≤ nd ∧ ns ≤ nd ∧ np ≤ nd) → 80 ≤ nw → 40 ≤ nq →
      ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nc →
      ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.PinsLaw (TM M V) →
      (ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.rmIC (TM M V) nd).Meets 0
        (Kraken.Labels.label! "ib_reduce_members"))
    (h_ps : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (W : ConLecheX86.F2.Prove.F7.KView)
      (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (_hK : K = (TM M V).K) (_hIt : I = (TM M V).I), ∀ np : Nat, 656 ≤ np →
      ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ np →
      (ConLecheX86.F2.Prove.F11.Drv.passICE (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN)
        (ConLecheX86.F2.Prove.F11.Drv.envLinkE W) (PassRecG FAv) TailPL (ConLecheX86.F2.Prove.F11.Drv.PassPS FAv) np).Meets 0
        (Kraken.Labels.label! "ib_check_block_pass"))
    (h_tl : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (W : ConLecheX86.F2.Prove.F7.KView)
      (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (_hK : K = (TM M V).K) (_hIt : I = (TM M V).I), ∀ (BK : BlockRel),
      (∀ R0 b pa p block, BK R0 b pa p block →
        ConLecheX86.Prove.F11.G2.ShapeIn R0 b pa p ∧ ConLecheX86.Prove.F11.Tbl.NamesAgree p) → ∀ (nl : Nat),
      ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ nl →
      (ConLecheX86.F2.Prove.F11.Drv.tailEC W K I hI hN (PassRecG FAv) TailPL TabsQV BK nl).Meets 0
        (Kraken.Labels.label! "ib_check_block_tail"))
    (hisrec : ∀ [XHost] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L →
      ∀ {k k_ma k_lh k_ww : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_is_rec k →
      XInfixAt ConLecheX86.Text.Version37.fn.ib_mentions_any k_ma → XInfixAt ConLecheX86.Text.F2.fn.lps_has k_lh →
      XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_ww →
      ∀ (nd : Nat), nd + 8 ≤ ConLecheX86.Prove.F7.cStackSlack → 80 ≤ nd →
      (ConLecheX86.F2.Prove.F11.G2.isRecC T).Meets 0 (Kraken.Labels.label! "ib_is_rec"))
    (hfl : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (W : ConLecheX86.F2.Prove.F7.KView)
      (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (_hK : K = (TM M V).K) (_hIt : I = (TM M V).I), ∀ ntb : Nat, 608 ≤ ntb →
      (ConLecheX86.F2.Prove.F11.Tbl.flagsProjG (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) FAv ntb).Meets 0
        (Kraken.Labels.label! "ib_flags_at"))
    (hspb : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (W : ConLecheX86.F2.Prove.F7.KView)
      (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (_hK : K = (TM M V).K) (_hIt : I = (TM M V).I), ∀ ntb : Nat, 608 ≤ ntb →
      (ConLecheX86.F2.Prove.F11.Tbl.spbKC (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) ntb).Meets 0
        (Kraken.Labels.label! "ib_struct_proj_bodies"))
    (hfill :
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k →
        ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_name_nodup k →
        ConLecheX86.Prove.F11.G0.nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] {k : Nat},
        XInfixAt ConLecheX86.Text.Version37.fn.ib_reduce_members k → ∀ (nd na nc nw ns np nq : Nat),
        (na ≤ nd ∧ nc ≤ nd ∧ nw ≤ nd ∧ nq ≤ nd ∧ ns ≤ nd ∧ np ≤ nd) → 80 ≤ nw → 40 ≤ nq →
        ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nc →
        ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.PinsLaw (TM M V) →
        (ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.rmIC (TM M V) nd).Meets 0
          (Kraken.Labels.label! "ib_reduce_members")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
        XInfixAt ConLecheX86.Text.F2.fn.ib_is_rec k →
        ∀ {L2 : Lim2} {Lw : ConLecheX86.F2.Prove.View.WholeLaws L2},
        T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw →
        (ConLecheX86.F2.Prove.F11.G2.isRecC T).Meets 0 (Kraken.Labels.label! "ib_is_rec")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.ovl_pop_to k →
        ConLecheX86.F2.Prove.Env.ovlPopToC.Meets 0 (Kraken.Labels.label! "ovl_pop_to")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (W : ConLecheX86.F2.Prove.F7.KView)
        (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
        (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
        (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
        (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (_hK : K = (TM M V).K) (_hIt : I = (TM M V).I), ∀ ntb : Nat, 608 ≤ ntb →
        (ConLecheX86.F2.Prove.F11.Tbl.flagsProjG (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) FAv ntb).Meets 0
          (Kraken.Labels.label! "ib_flags_at")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (W : ConLecheX86.F2.Prove.F7.KView)
        (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
        (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
        (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
        (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (_hK : K = (TM M V).K) (_hIt : I = (TM M V).I), ∀ ntb : Nat, 608 ≤ ntb →
        (ConLecheX86.F2.Prove.F11.Tbl.spbKC (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) ntb).Meets 0
          (Kraken.Labels.label! "ib_struct_proj_bodies")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (W : ConLecheX86.F2.Prove.F7.KView)
        (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
        (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
        (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
        (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (_hK : K = (TM M V).K) (_hIt : I = (TM M V).I), ∀ np : Nat, 656 ≤ np →
        ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ np →
        (ConLecheX86.F2.Prove.F11.Drv.passICE (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN)
          (ConLecheX86.F2.Prove.F11.Drv.envLinkE W) (PassRecG FAv) TailPL (ConLecheX86.F2.Prove.F11.Drv.PassPS FAv) np).Meets 0
          (Kraken.Labels.label! "ib_check_block_pass")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (W : ConLecheX86.F2.Prove.F7.KView)
        (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
        (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
        (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
        (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (_hK : K = (TM M V).K) (_hIt : I = (TM M V).I), ∀ (BK : BlockRel),
        (∀ R0 b pa p block, BK R0 b pa p block →
          ConLecheX86.Prove.F11.G2.ShapeIn R0 b pa p ∧ ConLecheX86.Prove.F11.Tbl.NamesAgree p) → ∀ (nl : Nat),
        ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ nl →
        (ConLecheX86.F2.Prove.F11.Drv.tailEC W K I hI hN (PassRecG FAv) TailPL TabsQV BK nl).Meets 0
          (Kraken.Labels.label! "ib_check_block_tail")) →
      ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (W : ConLecheX86.F2.Prove.F7.KView)
        (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
        (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
        (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
        (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
        (_hK : K = (TM M V).K) (_hIt : I = (TM M V).I) {k : Nat},
        XInfixAt ConLecheX86.Text.F2.fn.ib_check_block k → ∀ (nd na nr np nt nl no : Nat),
        (na ≤ nd ∧ 64 + nr ≤ nd ∧ 64 + np ≤ nd ∧ nt ≤ nd ∧ 48 + nl ≤ nd ∧ no ≤ nd ∧ 32 ≤ nd ∧ 656 ≤ np) →
        (ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ np ∧ ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nr ∧
          ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ nl) →
        ∀ (BK : BlockRel),
        (∀ R0 b pa p block, BK R0 b pa p block →
          ConLecheX86.Prove.F11.G2.ShapeIn R0 b pa p ∧ ConLecheX86.Prove.F11.Tbl.NamesAgree p) →
        ConLecheX86.F2.Prove.F11.Drv.BoolPinsLaw (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) →
        ConLecheX86.F2.Prove.F11.Drv.CheckBlock.PSTransfer (ConLecheX86.F2.Prove.F11.Drv.PassPS FAv) →
        (ConLecheX86.F2.Prove.F11.Drv.cbIC W K I hI hN TabsQV BK FAv (ConLecheX86.F2.Prove.F11.Drv.PassPS FAv) nd).Meets 0
          (Kraken.Labels.label! "ib_check_block")),
    (ConLecheX86.F2.Prove.F11.Drv.cbIC (WM M V) (KnM V.L2) (TM M V).I (TM M V).I_eq (TM M V).cells_noRO
        TabsQV ConLecheX86.Prove.F11.Blk.GlueCb.bkW FAv (ConLecheX86.F2.Prove.F11.Drv.PassPS FAv) 4000).Meets 0
      (Kraken.Labels.label! "ib_check_block")

end CopyCb

section CopyCbInd
set_option linter.unusedVariables false
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86 ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F11.Drv (BlockRel TabsQV PassRecG TailPL)
open ConLecheX86.F2.Compose.Values.IndOutM (WM KnM)

local notation "FAv" => ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView
local notation "TM" => ConLecheX86.F2.Compose.TierM.tierOfMR

theorem ind_atCbIpM [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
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
    (hCG : ∀ (_ : ConLecheX86.Text.F2.fn.ib_alloc <:+: ConLecheX86.Text.Version37.code)
        (_ : ConLecheX86.Text.F2.fn.ib_strip_pis <:+: ConLecheX86.Text.Version37.code)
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
        XInfixAt ConLecheX86.Text.Version37.fn.lvl_equiv ke → XInfixAt ConLecheX86.Text.F2.fn.lvl_simplify ks →
        XInfixAt ConLecheX86.F2.Prove.Lvl.Leq.leqText kl → XInfixAt ConLecheX86.Text.Version37.fn.lvl_subst_m ksu →
        XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lsucc kls → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lmax klm →
        XInfixAt ConLecheX86.Text.Version37.fn.st_mk_limax kli → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lzero klz →
        XInfixAt ConLecheX86.Text.F2.fn.leqv_get kg → XInfixAt ConLecheX86.Text.F2.fn.leqv_put kp →
        XInfixAt ConLecheX86.Text.Version37.fn.st_gen_fix kgf → ∀ m : Nat,
        (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) m).Meets 0
          (Kraken.Labels.label! "lvl_equiv"))
    (hPL : ∀ (M : LMap) (V : ConLecheX86.F2.Compose.Views) (nd : Nat), 24 ≤ nd →
        (ConLecheX86.F2.Prove.F11.Leaf.paramLevelsG (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_param_levels"))
    (hEdge : (∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.ovl_push k →
        ConLecheX86.F2.Prove.Env.ovlPushC.Meets 0 (Kraken.Labels.label! "ovl_push")) →
      ∀ {k k_op : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_install k →
      XInfixAt ConLecheX86.Text.Version37.fn.ovl_push k_op →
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
    (f_ib_reduce_members : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] {k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.ib_reduce_members k → ∀ (nd na nc nw ns np nq : Nat),
      (na ≤ nd ∧ nc ≤ nd ∧ nw ≤ nd ∧ nq ≤ nd ∧ ns ≤ nd ∧ np ≤ nd) → 80 ≤ nw → 40 ≤ nq →
      ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nc →
      ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.PinsLaw (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)) →
      (ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.rmIC (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)) nd).Meets 0
        (Kraken.Labels.label! "ib_reduce_members"))
    (h_ps : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] (W : ConLecheX86.F2.Prove.F7.KView)
      (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL)
      (_hK : K = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).K) (_hIt : I = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I), ∀ np : Nat, 656 ≤ np →
      ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ np →
      (ConLecheX86.F2.Prove.F11.Drv.passICE (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN)
        (ConLecheX86.F2.Prove.F11.Drv.envLinkE W) (PassRecG FAv) TailPL (ConLecheX86.F2.Prove.F11.Drv.PassPS FAv) np).Meets 0
        (Kraken.Labels.label! "ib_check_block_pass"))
    (h_tl : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] (W : ConLecheX86.F2.Prove.F7.KView)
      (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL)
      (_hK : K = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).K) (_hIt : I = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I), ∀ (BK : BlockRel),
      (∀ R0 b pa p block, BK R0 b pa p block →
        ConLecheX86.Prove.F11.G2.ShapeIn R0 b pa p ∧ ConLecheX86.Prove.F11.Tbl.NamesAgree p) → ∀ (nl : Nat),
      ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ nl →
      (ConLecheX86.F2.Prove.F11.Drv.tailEC W K I hI hN (PassRecG FAv) TailPL TabsQV BK nl).Meets 0
        (Kraken.Labels.label! "ib_check_block_tail"))
    (hisrec : ∀ [XHost] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L →
      ∀ {k k_ma k_lh k_ww : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_is_rec k →
      XInfixAt ConLecheX86.Text.Version37.fn.ib_mentions_any k_ma → XInfixAt ConLecheX86.Text.F2.fn.lps_has k_lh →
      XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_ww →
      ∀ (nd : Nat), nd + 8 ≤ ConLecheX86.Prove.F7.cStackSlack → 80 ≤ nd →
      (ConLecheX86.F2.Prove.F11.G2.isRecC T).Meets 0 (Kraken.Labels.label! "ib_is_rec"))
    (hfl : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] (W : ConLecheX86.F2.Prove.F7.KView)
      (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL)
      (_hK : K = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).K) (_hIt : I = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I), ∀ ntb : Nat, 608 ≤ ntb →
      (ConLecheX86.F2.Prove.F11.Tbl.flagsProjG (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) FAv ntb).Meets 0
        (Kraken.Labels.label! "ib_flags_at"))
    (hspb : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] (W : ConLecheX86.F2.Prove.F7.KView)
      (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL)
      (_hK : K = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).K) (_hIt : I = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I), ∀ ntb : Nat, 608 ≤ ntb →
      (ConLecheX86.F2.Prove.F11.Tbl.spbKC (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) ntb).Meets 0
        (Kraken.Labels.label! "ib_struct_proj_bodies"))
    (hfill :
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k →
        ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_name_nodup k →
        ConLecheX86.Prove.F11.G0.nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] {k : Nat},
        XInfixAt ConLecheX86.Text.Version37.fn.ib_reduce_members k → ∀ (nd na nc nw ns np nq : Nat),
        (na ≤ nd ∧ nc ≤ nd ∧ nw ≤ nd ∧ nq ≤ nd ∧ ns ≤ nd ∧ np ≤ nd) → 80 ≤ nw → 40 ≤ nq →
        ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nc →
        ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.PinsLaw (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)) →
        (ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.rmIC (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)) nd).Meets 0
          (Kraken.Labels.label! "ib_reduce_members")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
        XInfixAt ConLecheX86.Text.F2.fn.ib_is_rec k →
        ∀ {L2 : Lim2} {Lw : ConLecheX86.F2.Prove.View.WholeLaws L2},
        T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw →
        (ConLecheX86.F2.Prove.F11.G2.isRecC T).Meets 0 (Kraken.Labels.label! "ib_is_rec")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.ovl_pop_to k →
        ConLecheX86.F2.Prove.Env.ovlPopToC.Meets 0 (Kraken.Labels.label! "ovl_pop_to")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] (W : ConLecheX86.F2.Prove.F7.KView)
        (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
        (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
        (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
        (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL)
        (_hK : K = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).K) (_hIt : I = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I), ∀ ntb : Nat, 608 ≤ ntb →
        (ConLecheX86.F2.Prove.F11.Tbl.flagsProjG (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) FAv ntb).Meets 0
          (Kraken.Labels.label! "ib_flags_at")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] (W : ConLecheX86.F2.Prove.F7.KView)
        (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
        (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
        (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
        (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL)
        (_hK : K = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).K) (_hIt : I = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I), ∀ ntb : Nat, 608 ≤ ntb →
        (ConLecheX86.F2.Prove.F11.Tbl.spbKC (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) ntb).Meets 0
          (Kraken.Labels.label! "ib_struct_proj_bodies")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] (W : ConLecheX86.F2.Prove.F7.KView)
        (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
        (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
        (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
        (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL)
        (_hK : K = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).K) (_hIt : I = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I), ∀ np : Nat, 656 ≤ np →
        ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ np →
        (ConLecheX86.F2.Prove.F11.Drv.passICE (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN)
          (ConLecheX86.F2.Prove.F11.Drv.envLinkE W) (PassRecG FAv) TailPL (ConLecheX86.F2.Prove.F11.Drv.PassPS FAv) np).Meets 0
          (Kraken.Labels.label! "ib_check_block_pass")) →
      (∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] (W : ConLecheX86.F2.Prove.F7.KView)
        (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
        (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
        (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
        (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL)
        (_hK : K = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).K) (_hIt : I = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I), ∀ (BK : BlockRel),
        (∀ R0 b pa p block, BK R0 b pa p block →
          ConLecheX86.Prove.F11.G2.ShapeIn R0 b pa p ∧ ConLecheX86.Prove.F11.Tbl.NamesAgree p) → ∀ (nl : Nat),
        ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ nl →
        (ConLecheX86.F2.Prove.F11.Drv.tailEC W K I hI hN (PassRecG FAv) TailPL TabsQV BK nl).Meets 0
          (Kraken.Labels.label! "ib_check_block_tail")) →
      ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] (W : ConLecheX86.F2.Prove.F7.KView)
        (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
        (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
        (hN : ∀ S B x, NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
        (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL)
        (_hK : K = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).K) (_hIt : I = (TM M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)).I) {k : Nat},
        XInfixAt ConLecheX86.Text.F2.fn.ib_check_block k → ∀ (nd na nr np nt nl no : Nat),
        (na ≤ nd ∧ 64 + nr ≤ nd ∧ 64 + np ≤ nd ∧ nt ≤ nd ∧ 48 + nl ≤ nd ∧ no ≤ nd ∧ 32 ≤ nd ∧ 656 ≤ np) →
        (ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ np ∧ ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nr ∧
          ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ nl) →
        ∀ (BK : BlockRel),
        (∀ R0 b pa p block, BK R0 b pa p block →
          ConLecheX86.Prove.F11.G2.ShapeIn R0 b pa p ∧ ConLecheX86.Prove.F11.Tbl.NamesAgree p) →
        ConLecheX86.F2.Prove.F11.Drv.BoolPinsLaw (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN) →
        ConLecheX86.F2.Prove.F11.Drv.CheckBlock.PSTransfer (ConLecheX86.F2.Prove.F11.Drv.PassPS FAv) →
        (ConLecheX86.F2.Prove.F11.Drv.cbIC W K I hI hN TabsQV BK FAv (ConLecheX86.F2.Prove.F11.Drv.PassPS FAv) nd).Meets 0
          (Kraken.Labels.label! "ib_check_block"))
    (ind_atM' : HIndAtM') (cb_atM : HCbAtM)
    (ib_install_prefix_closed_of : HPrefixClosedOf) (env_install_block_closed : HEnvInstallBlockClosed)
    (instBridgeWholeM_closed : HInstBridgeWholeMClosed) (ovlPopToN_meets_tierOfM : HOvlPopToNMeetsTierOfM) :
    (ConLecheX86.Prove.F9.Decl.kindC
        (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M (ConLecheX86.F2.Compose.ValueM.outerAt (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).L2 M Lw)
          (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).LR).toIface (some 6)).Meets 0
      (Kraken.Labels.label! "ib_check_ind_decl") :=
  ind_atM' M hM n hIA hCG hLK hLT hPL hEdge hIR hCA hRF hCM
    (@cb_atM ConLecheX86.Text.Version37.rodata _ _ M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)
      @f_ib_reduce_members @h_ps @h_tl @hisrec @hfl @hspb @hfill)
    (ip_atM (ro := ConLecheX86.Text.Version37.rodata) M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n)
      ib_install_prefix_closed_of @env_install_block_closed instBridgeWholeM_closed ovlPopToN_meets_tierOfM)

end CopyCbInd

end ConLecheX86.F2.Compose.Values.IndAtIpM
