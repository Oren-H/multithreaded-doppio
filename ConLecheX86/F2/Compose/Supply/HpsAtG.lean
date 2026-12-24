import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Supply.HpsAtPClosed
import ConLecheX86.F2.Compose.Supply.GivenFClosed
import ConLecheX86.F2.Compose.Supply.CbPsMW
import ConLecheX86.F2.Prove.F11.Drv.PassTailPL
import ConLecheX86.F2.Compose.Closed.TeleTierMDis
import ConLecheX86.F2.Compose.Closed.CapsC3
import ConLecheX86.F2.Compose.Closed.PartCapsC3
import ConLecheX86.F2.Compose.Closed.ib_flags_at
import ConLecheX86.F2.Compose.Closed.TblSeedsM
import ConLecheX86.F2.Compose.F8C16
import ConLecheX86.F2.Compose.Supply.PartCrec
import ConLecheX86.F2.Compose.Supply.GivenIMc
import ConLecheX86.F2.Compose.Supply.IdxMDis
import ConLecheX86.F2.Compose.Supply.PartF
import ConLecheX86.F2.Compose.Bridge.InstListWEM
import ConLecheX86.F2.Compose.Closed.CtorsClosedMKnot
import ConLecheX86.F2.Compose.Supply.AgreeWsClosed
import ConLecheX86.F2.Compose.Closed.MjECMHpsClosed
import ConLecheX86.F2.Compose.Supply.SeedsC3MClosed
import ConLecheX86.F2.Compose.Supply.CtxDis
import ConLecheX86.F2.Compose.Closed.PosMClosed
import ConLecheX86.F2.Compose.Closed.NckC3MPaid
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

set_option autoImplicit false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.ValueM (MapAt viewsAt)

namespace ConLecheX86.F2.Compose.Supply.HpsAtG

theorem openPisC_wkE_fM_closed : ConLecheX86.F2.Compose.Supply.IdxM.OpenPisCWkEFM :=
  ConLecheX86.F2.Compose.Supply.IdxMDis.openPisC_wkE_fM_dis
    (by
      intro Y
      exact @ConLecheX86.F2.Compose.Supply.Part117.instList_dw_f Y)
    (by
      intro Y
      exact @ConLecheX86.F2.Compose.Bridge.instListWC_of_rangeC_EM Y)

theorem knotFns_at_g
    (hc3 : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
      (P : MapAt) (n : Nat),
      ConLecheX86.F2.Compose.KnotM.KnotFnsM P.M (viewsAt P.M P.Lw P.is n).WL := by
  intro _ _ P n
  exact ConLecheX86.F2.Compose.Supply.GivenFClosed.knotFns_at (fun M {_} hM V => hc3 M hM V) P n

theorem ctors_closedM_g :
    ∀ {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views),
      ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL →
      ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_ctors k →
        ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
          (ConLecheX86.F2.Prove.F11.G2.ctorsC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
            (Kraken.Labels.label! "ib_check_ctors") := 
  fun {ro} => @ConLecheX86.F2.Compose.Closed.CtorsClosedMKnot.ctors_closedM openPisC_wkE_fM_closed ro

theorem pos_c3M_g :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ (V : ConLecheX86.F2.Compose.Views),
      ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata],
        ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL →
        ∀ (T : ConLecheX86.F2.Prove.F11.TierI), T = ConLecheX86.F2.Compose.TierM.tierOfMR M V →
          ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_check_positivity k →
          ∀ nd : Nat, 192 ≤ nd →
          (ConLecheX86.F2.Prove.F11.NestN.Nctx.posC T nd).Meets 0 (Kraken.Labels.label! "ib_check_positivity") := 
  @ConLecheX86.F2.Compose.Closed.PosMClosed.pos_c3M

theorem cb_psM_g :
    ∀ [XHost] {code ro : Program} [HostOf code ro] {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap}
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
          (Kraken.Labels.label! "ib_check_block_pass") := by
  intro _ code ro _ M V t_cbp t_ci t_ct t_nx t_po t_cs t_tb t_al f_ci f_ct f_nx f_po f_cs f_tb f_al h_cbcX h_nsK
  exact ConLecheX86.F2.Compose.Supply.CbPsMW.cb_psM_w_closed (code := code) (ro := ro)
    (fun T {_} hk => ConLecheX86.F2.Prove.F11.Drv.ib_check_block_pass_meets_TailPL T hk)
    t_cbp t_ci t_ct t_nx t_po t_cs t_tb t_al f_ci f_ct f_nx f_po f_cs f_tb f_al h_cbcX h_nsK

theorem ib_check_tele_tierOfM_g :
    ∀ {ro : Program} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
      (V : ConLecheX86.F2.Compose.Views)
      (F : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro], ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL),
      ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] {k : Nat},
        XInfixAt ConLecheX86.Text.F2.fn.ib_check_tele k →
        ∀ nd : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nd →
          (ConLecheX86.F2.Prove.F11.G2.teleC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
            (Kraken.Labels.label! "ib_check_tele") := by
  intro ro M V F
  exact ConLecheX86.F2.Compose.Closed.TeleTierMDis.ib_check_tele_tierOfM_dis (ro := ro) M V F

theorem ib_check_agree_tierOfM_g :
    ∀ {code ro : Program} {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap}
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
            (Kraken.Labels.label! "ib_check_agree") := 
  @ConLecheX86.F2.Compose.Supply.AgreeWsClosed.ib_check_agree_tierOfM

theorem ib_with_sort_tierOfM_g :
    ∀ {code ro : Program} {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap}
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
            (Kraken.Labels.label! "ib_with_sort") := 
  @ConLecheX86.F2.Compose.Supply.AgreeWsClosed.ib_with_sort_tierOfM

theorem ib_caps_at_c3_g :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
      (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat), 16 ≤ nd →
      (ConLecheX86.F2.Prove.F11.G2.capsC T ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0
        (Kraken.Labels.label! "ib_caps_at") := by
  intro _ _ T nd h
  exact ConLecheX86.F2.Compose.Closed.CapsC3.ib_caps_at_c3
    @ConLecheX86.F2.Compose.Closed.PartCapsC3.ib_caps_at_closed_c3
    @ConLecheX86.F2.Compose.Closed.ib_flags_at_closed T nd h

theorem ctxC_c3M_closed_g :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (_hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views)
      (T : ConLecheX86.F2.Prove.F11.TierI), T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL →
      ∀ (nd : Nat), 128 ≤ nd →
      (ConLecheX86.F2.Prove.F11.NestN.Nctx.ctxC T ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0
        (Kraken.Labels.label! "ib_block_nest_ctx") := 
  @ConLecheX86.F2.Compose.Supply.CtxDis.ctxC_c3M_closed_dis

theorem ib_class_seeds_c3M_g :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (LW : ConLecheX86.F2.Prove.View.WholeLaws L2)
      (T : ConLecheX86.F2.Prove.F11.TierI), T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW →
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat), 96 ≤ nd →
      (ConLecheX86.F2.Prove.F11.G4.P3.ClassSeeds.seedsC T L nd).Meets 0 (Kraken.Labels.label! "ib_class_seeds") := 
  @ConLecheX86.F2.Compose.Supply.SeedsC3MClosed.ib_class_seeds_c3M_closed

theorem tbl_keep_c3M_g :
    ∀ {ro : Program},
      ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (T : ConLecheX86.F2.Prove.F11.TierI),
        (ConLecheX86.F2.Prove.F11.NestSt.tblKC T).Meets 0 (Kraken.Labels.label! "ib_nest_tbl") := by
  intro ro _ _ T
  exact ConLecheX86.F2.Compose.Closed.TblSeedsM.tbl_keep_c3M (ro := ro) T

theorem cbcX_c3M_g :
    ∀ {ro : Program} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (_hM : M.Is Lb)
      (V : ConLecheX86.F2.Compose.Views) [XHost] [HostOf ConLecheX86.Text.Version37.code ro]
      (_F : ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL),
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (nd : Nat),
        432 ≤ nd →
        (ConLecheX86.F2.Prove.F11.G4.P4.cbcXC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L (nd + 96)).Meets 0
          (Kraken.Labels.label! "ib_check_block_classes") := 
  @ConLecheX86.F2.Compose.Closed.MjECMHpsClosed.cbcX_c3M_closed

theorem seedsKC_c16M_g :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (_hM : M.Is Lb)
      (V : ConLecheX86.F2.Compose.Views) [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
      (_F : ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL),
      (ConLecheX86.F2.Prove.F11.Nest.seedsKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
        (Kraken.Labels.label! "ib_nest_seeds") := 
  @ConLecheX86.F2.Compose.Closed.NckC3MPaid.seedsKC_c16M_closed

theorem allF8_of3_c16_g :
    ∀ {ro : Program} (V : ConLecheX86.F2.Compose.Views),
      ConLecheX86.F2.Compose.AllF8 ConLecheX86.Text.Version37.code ro V := by
  intro ro V
  exact ConLecheX86.F2.Compose.F8C16.allF8_of3_c16 (ro := ro) V

theorem crecMake_meets_any_g :
    ∀ [XHost] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH)
      (I : IndCtx RState)
      (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
      (hN : ∀ S B x, SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
      (CR : ConLecheX86.Prove.Env.EnvImg → BitVec 64 → CInfoH → Prop)
      (hCR : ∀ e r c, ConLecheX86.Prove.F11.Blk.CR0 e r c → CR e r c) (nd : Nat) {k : Nat}
      (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_crec_make k),
      (ConLecheX86.F2.Prove.F11.G2.crecMakeIC (ConLecheX86.F2.Prove.F11.Blk.envTier W K I hI hN) CR nd).Meets 0
        (Kraken.Labels.label! "ib_crec_make") := by
  intro _ W K I hI hN CR hCR nd k hk
  exact ConLecheX86.F2.Compose.Supply.PartCrec.crecMake_meets_any W K I hI hN CR hCR nd hk

theorem hps_at_g [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (hc3 : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL)
 :
    ∀ (P : MapAt) (n : Nat), ConLecheX86.F2.Compose.Supply.GivenIMc.HPsAt P n := by
  intro P n
  exact ConLecheX86.F2.Compose.Supply.HpsAtPClosed.hps_at (@knotFns_at_g hc3) @ctors_closedM_g @pos_c3M_g @cb_psM_g @ib_check_tele_tierOfM_g @ib_check_agree_tierOfM_g @ib_with_sort_tierOfM_g @ib_caps_at_c3_g @ctxC_c3M_closed_g @ib_class_seeds_c3M_g @tbl_keep_c3M_g @cbcX_c3M_g @seedsKC_c16M_g @allF8_of3_c16_g @crecMake_meets_any_g P n

end ConLecheX86.F2.Compose.Supply.HpsAtG
