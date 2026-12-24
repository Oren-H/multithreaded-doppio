import ConLecheX86.F2.Prove.Store.MkApp2Text
import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.F11.Drv.PassRecG
import ConLecheX86.Prove.F11.Drv.TailLocal
import ConLecheX86.Prove.F11.Drv.PassRec
import ConLecheX86.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.FieldsF8
import ConLecheX86.F2.Compose.Bridge.KnotTieM
import ConLecheX86.F2.Compose.Bridge.Alloc
import ConLecheX86.F2.Compose.Bridge.Ovl
import ConLecheX86.F2.Compose.Bridge.OvlM
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Prove.Env.OvlPush
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.PassSpecE
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckInds
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpecX
import ConLecheX86.F2.Prove.F11.Nest.Keeps158
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Prove.F11.Drv.CheckIndsText
import ConLecheX86.F2.Prove.Env.OvlPushText
import ConLecheX86.F2.Compose.Supply.ZeroWordsText

open Kraken.X64

set_option autoImplicit false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.HpsAtM

theorem ib_check_inds_capsM {code ro : Program} {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap}
    {V : ConLecheX86.F2.Compose.Views}
    (crecMake_meets_any : ∀ [XHost] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH)
      (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (CR : ConLecheX86.Prove.Env.EnvImg → BitVec 64 → CInfoH → Prop)
      (hCR : ∀ e r c, ConLecheX86.Prove.F11.Blk.CR0 e r c → CR e r c) (nd : Nat) {k : Nat}
      (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_crec_make k),
      (ConLecheX86.F2.Prove.F11.G2.crecMakeIC (ConLecheX86.F2.Prove.F11.Blk.envTier W K I hI hN) CR nd).Meets 0
        (Kraken.Labels.label! "ib_crec_make"))
    (caps : ∀ [XHost] [HostOf code ro] (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_caps_at k →
      ∀ nd : Nat, 16 ≤ nd →
        (ConLecheX86.F2.Prove.F11.G2.capsC T ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0
          (Kraken.Labels.label! "ib_caps_at"))
    (inf_alloc : ConLecheX86.Text.F2.fn.ib_alloc <:+: code)
    (inf_tele : ConLecheX86.Text.F2.fn.ib_check_tele <:+: code)
    (inf_agree : ConLecheX86.Text.F2.fn.ib_check_agree <:+: code)
    (inf_caps : ConLecheX86.Text.F2.fn.ib_caps_at <:+: code)
    (inf_ws : ConLecheX86.Text.F2.fn.ib_with_sort <:+: code)
    (inf_cm : ConLecheX86.Text.F2.fn.ib_crec_make <:+: code)
    (inf_op : ConLecheX86.Text.Version37.fn.ovl_push <:+: code)
    (inf_xe : ConLecheX86.Text.Version37.fn.x2_ends <:+: code)
    (h_tele : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_tele k →
      ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
        (ConLecheX86.F2.Prove.F11.G2.teleC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_check_tele"))
    (h_agree : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_agree k →
      ∀ nd : Nat, 80 ≤ nd →
        (ConLecheX86.F2.Prove.F11.G2.agreeC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_check_agree"))
    (h_ws : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_with_sort k →
      ∀ nd : Nat, 80 ≤ nd →
        (ConLecheX86.F2.Prove.F11.Drv.withSortIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_with_sort")) :
    ∀ [XHost] [HostOf code ro] {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_check_inds k → ∀ (nd nt ng nw na nc nm np : Nat),
      (nt ≤ nd ∧ ng ≤ nd ∧ nw ≤ nd ∧ na ≤ nd ∧ nc ≤ nd ∧ nm ≤ nd ∧ np ≤ nd) →
      ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
      72 + nd ≤ ConLecheX86.Prove.F7.cStackSlack →
      (ConLecheX86.F2.Prove.F11.Drv.ciIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
        ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0
        (Kraken.Labels.label! "ib_check_inds") := by
  intro _ _ k hk nd _nt _ng _nw _na _nc _nm _np _hle hC hsl
  have h80 : 80 ≤ nd := by
    have h := hC
    simp only [ConLecheX86.F2.Prove.F9.Arms.ccvNeed, ConLecheX86.F2.Prove.F9.Arms.calleeNeed] at h
    lia
  obtain ⟨_, h_al⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) inf_alloc
  obtain ⟨_, h_tl⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) inf_tele
  obtain ⟨_, h_ag⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) inf_agree
  obtain ⟨_, h_ca⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) inf_caps
  obtain ⟨_, h_wsk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) inf_ws
  obtain ⟨_, h_cm⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) inf_cm
  obtain ⟨_, h_op⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) inf_op
  obtain ⟨_, h_xe⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) inf_xe
  exact ConLecheX86.F2.Prove.F11.Drv.CheckInds.ib_check_inds_meets (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hk
    nd nd nd nd nd nd nd nd
    ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    hsl ConLecheX86.Prove.F11.Blk.CR0 ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView
    (h_tele h_tl nd hC) (h_agree h_ag nd (by lia))
    (h_ws h_wsk nd h80)
    (ConLecheX86.F2.Compose.Bridge.allocIC_of_ibAllocC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd
      (ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 h_al))
    (caps (ConLecheX86.F2.Compose.TierM.tierOfMR M V) h_ca nd (by lia))
    (crecMake_meets_any (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO
      ConLecheX86.Prove.F11.Blk.CR0 (fun _ _ _ h => h) nd h_cm)
    (ConLecheX86.F2.Compose.Bridge.ovlPushIC_of_ovlPushC V.L2 (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I_eq (ConLecheX86.F2.Compose.TierM.tierOfMR M V).cells_noRO
      (ConLecheX86.F2.Compose.Bridge.OvlM.ovlLaws_wholeM M V.WL) ConLecheX86.Prove.F11.Blk.CR0 (fun _ _ _ h => h) nd
      (ConLecheX86.F2.Prove.Env.OvlPush.ovl_push_meets h_op h_xe))

theorem hps_atM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (hM : M.Is Lb)
    (V : ConLecheX86.F2.Compose.Views)
    (F : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata],
      ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL)
    (f_ib_check_ctors : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
      {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_ctors k →
      ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
      (ConLecheX86.F2.Prove.F11.G2.ctorsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "ib_check_ctors"))
    (f_ib_check_positivity : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
      (T : ConLecheX86.F2.Prove.F11.TierI), T = ConLecheX86.F2.Compose.TierM.tierOfMR M V →
      ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_positivity k →
      ∀ nd : Nat, 192 ≤ nd →
      (ConLecheX86.F2.Prove.F11.NestN.Nctx.posC T nd).Meets 0 (Kraken.Labels.label! "ib_check_positivity"))
    (cb_psM : ∀ [XHost] {code ro : Program} [HostOf code ro] {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap}
      {V : ConLecheX86.F2.Compose.Views}
      (t_cbp : ConLecheX86.Text.F2.fn.ib_check_block_pass <:+: code)
      (t_ci : ConLecheX86.Text.F2.fn.ib_check_inds <:+: code)
      (t_ct : ConLecheX86.Text.F2.fn.ib_check_ctors <:+: code)
      (t_nx : ConLecheX86.Text.F2.fn.ib_block_nest_ctx <:+: code)
      (t_po : ConLecheX86.Text.F2.fn.ib_check_positivity <:+: code)
      (t_cs : ConLecheX86.Text.F2.fn.ib_class_seeds <:+: code)
      (t_tb : ConLecheX86.Text.F2.fn.ib_nest_state <:+: code)
      (t_al : ConLecheX86.Text.F2.fn.ib_alloc <:+: code)
      (f_ib_check_inds : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_inds k →
        ∀ (nd nt ng nw na nc nm np : Nat),
        (nt ≤ nd ∧ ng ≤ nd ∧ nw ≤ nd ∧ na ≤ nd ∧ nc ≤ nd ∧ nm ≤ nd ∧ np ≤ nd) →
        ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd → 72 + nd ≤ ConLecheX86.Prove.F7.cStackSlack →
        (ConLecheX86.F2.Prove.F11.Drv.ciIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
          ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0 (Kraken.Labels.label! "ib_check_inds"))
      (f_ib_check_ctors : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_ctors k →
        ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
        (ConLecheX86.F2.Prove.F11.G2.ctorsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_check_ctors"))
      (f_ib_block_nest_ctx : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
        XInfixAt ConLecheX86.Text.F2.fn.ib_block_nest_ctx k →
        ∀ {Lw : ConLecheX86.F2.Prove.View.WholeLaws V.L2},
        T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw →
        ∀ nd : Nat, 128 ≤ nd →
        (ConLecheX86.F2.Prove.F11.NestN.Nctx.ctxC T ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0
          (Kraken.Labels.label! "ib_block_nest_ctx"))
      (f_ib_check_positivity : ∀ (T : ConLecheX86.F2.Prove.F11.TierI),
        T = ConLecheX86.F2.Compose.TierM.tierOfMR M V →
        ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_positivity k →
        ∀ nd : Nat, 192 ≤ nd →
        (ConLecheX86.F2.Prove.F11.NestN.Nctx.posC T nd).Meets 0 (Kraken.Labels.label! "ib_check_positivity"))
      (f_ib_class_seeds : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)
        {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_class_seeds k → ∀ (nd : Nat), 96 ≤ nd →
        T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL →
        (∀ S B x, X86WP.Heap.SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells T.V S B x)) →
        (ConLecheX86.F2.Prove.F11.G4.P3.ClassSeeds.seedsC T L nd).Meets 0 (Kraken.Labels.label! "ib_class_seeds"))
      (f_ib_nest_tbl : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
        XInfixAt ConLecheX86.Text.F2.fn.ib_nest_state k →
        (ConLecheX86.F2.Prove.F11.NestSt.tblKC T).Meets 0 (Kraken.Labels.label! "ib_nest_tbl"))
      (f_ib_alloc : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k →
        ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
      (h_cbcX : ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V)
        (nd : Nat), 432 ≤ nd →
        (ConLecheX86.F2.Prove.F11.G4.P4.cbcXC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L (nd + 96)).Meets 0
          (Kraken.Labels.label! "ib_check_block_classes"))
      (h_nsK : (ConLecheX86.F2.Prove.F11.Nest.seedsKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
        (Kraken.Labels.label! "ib_nest_seeds")),
      ∀ (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
        (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
        (hN : ∀ S B x, SepProp.NoRO
          (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)),
        W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL →
        K = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K →
        I = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I →
        ∀ np : Nat, 656 ≤ np → ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ np →
        (ConLecheX86.F2.Prove.F11.Drv.passICE (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN)
          (ConLecheX86.F2.Prove.F11.Drv.envLinkE W)
          (ConLecheX86.Prove.F11.Drv.PassRecG ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView)
          ConLecheX86.Prove.F11.Drv.TailPL
          (ConLecheX86.Prove.F11.Drv.PassPS ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView) np).Meets 0
          (Kraken.Labels.label! "ib_check_block_pass"))
    (ib_check_tele_tierOfM : ∀ {ro : Program} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
      (V : ConLecheX86.F2.Compose.Views)
      (F : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro], ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL),
      ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] {k : Nat},
        XInfixAt ConLecheX86.Text.F2.fn.ib_check_tele k →
        ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
          (ConLecheX86.F2.Prove.F11.G2.teleC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
            (Kraken.Labels.label! "ib_check_tele"))
    (ib_check_agree_tierOfM : ∀ {code ro : Program} {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap}
      {V : ConLecheX86.F2.Compose.Views}
      (F8 : ConLecheX86.F2.Compose.AllF8 code ro V)
      (F : ∀ [XHost] [HostOf code ro], ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL)
      (inf_op : ConLecheX86.Text.F2.fn.ib_open_pis <:+: code)
      (inf_mf : ConLecheX86.Text.Version37.fn.st_mk_fvar <:+: code)
      (inf_gf : ConLecheX86.Text.Version37.fn.st_gen_fix <:+: code)
      (inf_il : ConLecheX86.Text.F2.fn.inst_list <:+: code)
      (inf_rm : ConLecheX86.Text.Version37.fn.inst_rev_m <:+: code)
      (inf_app : ConLecheX86.Text.Version37.fn.st_mk_app <:+: code)
      (inf_lam : ConLecheX86.Text.Version37.fn.st_mk_lam <:+: code)
      (inf_pi : ConLecheX86.Text.Version37.fn.st_mk_pi <:+: code)
      (inf_bv : ConLecheX86.Text.Version37.fn.st_mk_bvar <:+: code)
      (inf_let : ConLecheX86.Text.Version37.fn.st_mk_let <:+: code)
      (inf_pj : ConLecheX86.Text.Version37.fn.st_mk_proj <:+: code)
      (inf_ww : ConLecheX86.Text.F2.fn.walk_wrap <:+: code)
      (inf_sd : ConLecheX86.Text.F2.fn.ib_check_struct_doms <:+: code)
      (inf_eqv : ConLecheX86.Text.Version37.fn.lvl_equiv <:+: code)
      (inf_simp : ConLecheX86.Text.F2.fn.lvl_simplify <:+: code)
      (inf_leq : ConLecheX86.F2.Prove.Lvl.Leq.leqText <:+: code)
      (inf_subst : ConLecheX86.Text.Version37.fn.lvl_subst_m <:+: code)
      (inf_succ : ConLecheX86.Text.Version37.fn.st_mk_lsucc <:+: code)
      (inf_max : ConLecheX86.Text.Version37.fn.st_mk_lmax <:+: code)
      (inf_imax : ConLecheX86.Text.Version37.fn.st_mk_limax <:+: code)
      (inf_zero : ConLecheX86.Text.Version37.fn.st_mk_lzero <:+: code)
      (inf_get : ConLecheX86.Text.F2.fn.leqv_get <:+: code)
      (inf_put : ConLecheX86.Text.F2.fn.leqv_put <:+: code),
      ∀ [XHost] [HostOf code ro] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_agree k →
        ∀ nd : Nat, 80 ≤ nd →
          (ConLecheX86.F2.Prove.F11.G2.agreeC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
            (Kraken.Labels.label! "ib_check_agree"))
    (ib_with_sort_tierOfM : ∀ {code ro : Program} {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap}
      {V : ConLecheX86.F2.Compose.Views}
      (inf_alloc : ConLecheX86.Text.F2.fn.ib_alloc <:+: code)
      (inf_gf : ConLecheX86.Text.Version37.fn.st_gen_fix <:+: code)
      (inf_lz : ConLecheX86.Text.Version37.fn.st_mk_lzero <:+: code)
      (inf_eqv : ConLecheX86.Text.Version37.fn.lvl_equiv <:+: code)
      (inf_simp : ConLecheX86.Text.F2.fn.lvl_simplify <:+: code)
      (inf_leq : ConLecheX86.F2.Prove.Lvl.Leq.leqText <:+: code)
      (inf_subst : ConLecheX86.Text.Version37.fn.lvl_subst_m <:+: code)
      (inf_succ : ConLecheX86.Text.Version37.fn.st_mk_lsucc <:+: code)
      (inf_max : ConLecheX86.Text.Version37.fn.st_mk_lmax <:+: code)
      (inf_imax : ConLecheX86.Text.Version37.fn.st_mk_limax <:+: code)
      (inf_get : ConLecheX86.Text.F2.fn.leqv_get <:+: code)
      (inf_put : ConLecheX86.Text.F2.fn.leqv_put <:+: code),
      ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_with_sort k →
        ∀ nd : Nat, 80 ≤ nd →
          (ConLecheX86.F2.Prove.F11.Drv.withSortIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
            (Kraken.Labels.label! "ib_with_sort"))
    (ib_caps_at_c3 : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
      (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat), 16 ≤ nd →
      (ConLecheX86.F2.Prove.F11.G2.capsC T ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0
        (Kraken.Labels.label! "ib_caps_at"))
    (ctxC_c3M_closed : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (_hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views)
      (T : ConLecheX86.F2.Prove.F11.TierI), T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL →
      ∀ (nd : Nat), 128 ≤ nd →
      (ConLecheX86.F2.Prove.F11.NestN.Nctx.ctxC T ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0
        (Kraken.Labels.label! "ib_block_nest_ctx"))
    (ib_class_seeds_c3M : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (LW : ConLecheX86.F2.Prove.View.WholeLaws L2)
      (T : ConLecheX86.F2.Prove.F11.TierI), T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW →
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat), 96 ≤ nd →
      (ConLecheX86.F2.Prove.F11.G4.P3.ClassSeeds.seedsC T L nd).Meets 0 (Kraken.Labels.label! "ib_class_seeds"))
    (tbl_keep_c3M : ∀ {ro : Program},
      ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (T : ConLecheX86.F2.Prove.F11.TierI),
        (ConLecheX86.F2.Prove.F11.NestSt.tblKC T).Meets 0 (Kraken.Labels.label! "ib_nest_tbl"))
    (cbcX_c3M : ∀ {ro : Program} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (_hM : M.Is Lb)
      (V : ConLecheX86.F2.Compose.Views) [XHost] [HostOf ConLecheX86.Text.Version37.code ro]
      (_F : ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL),
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (nd : Nat),
        432 ≤ nd →
        (ConLecheX86.F2.Prove.F11.G4.P4.cbcXC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L (nd + 96)).Meets 0
          (Kraken.Labels.label! "ib_check_block_classes"))
    (seedsKC_c16M : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (_hM : M.Is Lb)
      (V : ConLecheX86.F2.Compose.Views) [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
      (_F : ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL),
      (ConLecheX86.F2.Prove.F11.Nest.seedsKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
        (Kraken.Labels.label! "ib_nest_seeds"))
    (allF8_of3_c16 : ∀ {ro : Program} (V : ConLecheX86.F2.Compose.Views),
      ConLecheX86.F2.Compose.AllF8 ConLecheX86.Text.Version37.code ro V)
    (crecMake_meets_any : ∀ [XHost] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH)
      (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (CR : ConLecheX86.Prove.Env.EnvImg → BitVec 64 → CInfoH → Prop)
      (hCR : ∀ e r c, ConLecheX86.Prove.F11.Blk.CR0 e r c → CR e r c) (nd : Nat) {k : Nat}
      (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_crec_make k),
      (ConLecheX86.F2.Prove.F11.G2.crecMakeIC (ConLecheX86.F2.Prove.F11.Blk.envTier W K I hI hN) CR nd).Meets 0
        (Kraken.Labels.label! "ib_crec_make")) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
      (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, SepProp.NoRO
        (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)),
      W = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL →
      K = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K →
      I = (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I →
      ∀ np : Nat, 656 ≤ np → ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ np →
      (ConLecheX86.F2.Prove.F11.Drv.passICE (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN)
        (ConLecheX86.F2.Prove.F11.Drv.envLinkE W)
        (ConLecheX86.Prove.F11.Drv.PassRecG ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView)
        ConLecheX86.Prove.F11.Drv.TailPL
        (ConLecheX86.Prove.F11.Drv.PassPS ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView) np).Meets 0
        (Kraken.Labels.label! "ib_check_block_pass") := by
  intro _ _ W K I hI hN hW hK hIt np h656 hcc
  have F0 : ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL := F
  have F8 : ConLecheX86.F2.Compose.AllF8 ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata V :=
    allF8_of3_c16 (ro := ConLecheX86.Text.Version37.rodata) V
  have h_tele : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_check_tele k →
      ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
        (ConLecheX86.F2.Prove.F11.G2.teleC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_check_tele") :=
    ib_check_tele_tierOfM (ro := ConLecheX86.Text.Version37.rodata) M V F
  have h_agree : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_check_agree k →
      ∀ nd : Nat, 80 ≤ nd →
        (ConLecheX86.F2.Prove.F11.G2.agreeC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_check_agree") :=
    ib_check_agree_tierOfM (M := M) F8 F
    ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_open_pis ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_fvar
    ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_gen_fix ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_inst_list
    ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_inst_rev_m ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_lam ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_pi
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_bvar ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_let
    ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Leaf1_ib_check_struct_doms
    ConLecheX86.F2.Compose.Placed3.inf3t_Lvl1_lvl_equiv ConLecheX86.F2.Compose.Placed3.inf3t_Lvl1_lvl_simplify
    ConLecheX86.F2.Compose.Placed3.inf3t_Lvl1_lvl_leq ConLecheX86.F2.Compose.Placed3.inf3_lvl_subst_m
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lsucc ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lmax
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_limax ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lzero
    ConLecheX86.F2.Compose.Placed3.inf3t_F8BMemo1_leqv_get ConLecheX86.F2.Compose.Placed3.inf3t_F8BMemo1_leqv_put
  have h_ws : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_with_sort k →
      ∀ nd : Nat, 80 ≤ nd →
        (ConLecheX86.F2.Prove.F11.Drv.withSortIC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_with_sort") :=
    ib_with_sort_tierOfM (code := ConLecheX86.Text.Version37.code) (ro := ConLecheX86.Text.Version37.rodata) (M := M)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_alloc ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_gen_fix
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lzero ConLecheX86.F2.Compose.Placed3.inf3t_Lvl1_lvl_equiv
    ConLecheX86.F2.Compose.Placed3.inf3t_Lvl1_lvl_simplify ConLecheX86.F2.Compose.Placed3.inf3t_Lvl1_lvl_leq
    ConLecheX86.F2.Compose.Placed3.inf3_lvl_subst_m ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lsucc
    ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lmax ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_limax
    ConLecheX86.F2.Compose.Placed3.inf3t_F8BMemo1_leqv_get ConLecheX86.F2.Compose.Placed3.inf3t_F8BMemo1_leqv_put
  have caps : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
      (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_caps_at k →
      ∀ nd : Nat, 16 ≤ nd →
        (ConLecheX86.F2.Prove.F11.G2.capsC T ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0
          (Kraken.Labels.label! "ib_caps_at") := by
    intro _ _ T _k _ nd hnd
    exact ib_caps_at_c3 T nd hnd
  exact cb_psM (code := ConLecheX86.Text.Version37.code) (ro := ConLecheX86.Text.Version37.rodata) (M := M) (V := V)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Drv1_ib_check_block_pass
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Drv1_ib_check_inds
    ConLecheX86.F2.Compose.Placed3.inf3t_F11G2_1_ib_check_ctors
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Nctx1_ib_block_nest_ctx
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Nctx1_ib_check_positivity
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Gen1_ib_class_seeds
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Nest1_ib_nest_state
    ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_alloc
    (ib_check_inds_capsM (code := ConLecheX86.Text.Version37.code)
      (ro := ConLecheX86.Text.Version37.rodata) (M := M) (V := V) crecMake_meets_any caps
      ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_alloc ConLecheX86.F2.Compose.Placed3.inf3t_F11G2_1_ib_check_tele
      ConLecheX86.F2.Compose.Placed3.inf3t_F11G2_1_ib_check_agree ConLecheX86.F2.Compose.Placed3.inf3t_F11G2_1_ib_caps_at
      ConLecheX86.F2.Compose.Placed3.inf3t_F11Blk1_ib_with_sort ConLecheX86.F2.Compose.Placed3.inf3t_F11Crec1_ib_crec_make
      ConLecheX86.F2.Compose.Placed3.inf3t_G6a1_ovl_push ConLecheX86.F2.Compose.Placed3.inf3_x2_ends h_tele h_agree h_ws)
    f_ib_check_ctors
    (fun T {_k} _ {_Lw} hV nd h112 => ctxC_c3M_closed M hM V T hV nd h112)
    f_ib_check_positivity
    (fun T L {_k} _ nd hnd hV _ => ib_class_seeds_c3M M V.WL T hV L nd hnd)
    (fun T {_k} _ => tbl_keep_c3M (ro := ConLecheX86.Text.Version37.rodata) T)
    (fun {_k} hk => ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 hk)
    (cbcX_c3M (ro := ConLecheX86.Text.Version37.rodata) M hM V F0)
    (seedsKC_c16M M hM V F0)
    W K I hI hN hW hK hIt np h656 hcc

end ConLecheX86.F2.Compose.Supply.HpsAtM
