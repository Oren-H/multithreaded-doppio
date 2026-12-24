import ConLecheX86.F2.Compose.Bridge.RfvDoor
import ConLecheX86.F2.Compose.Bridge.RappDoor
import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86.Compose.Bridge.B11Gen
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Values.SeedsC3
import ConLecheX86.F2.Compose.Values.F2C3
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Compose.Bridge.MakerKnotM
import ConLecheX86.F2.Compose.Bridge.Alloc
import ConLecheX86.F2.Compose.Bridge.LvlEquivK
import ConLecheX86.F2.Compose.Bridge.RfvK
import ConLecheX86.F2.Compose.Closed.ib_alloc
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.G4.P3SeedsMeets
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.F11.NestN.UniformK
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.G2.AbsSortsK
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.ReplaceK
import ConLecheX86.F2.Prove.F11.RappC
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.HolesAtF2
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.F11.Iota.FlagsAtMeets
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.GenMkFull2
import ConLecheX86.F2.Prove.Store.GenMk0Full2
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.F5.MkAppN2
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.F5.InstListText
import ConLecheX86.F2.Compose.Values.ParamLevelsM
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Compose.Supply.ZeroWordsText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model (Lim2)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Prove.F11 (TierI)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.Prove.F7 (cStackSlack)

namespace ConLecheX86.F2.Compose.Supply.CbPsPortsM

/-! ## The named hypotheses -/

variable
  (replaceFVarsRK : ∀ [XHost] (T : TierI), Nat →
    Contract (ConLecheX86.F2.Prove.F7.KArgs T.V ConLecheX86.Prove.F11.G4.RfA))
  (g4ReplaceAppsEC_of_replaceAppsK : ∀ [XHost] (T : TierI) {nd : Nat} {entry : Int64},
    (ConLecheX86.F2.Prove.F11.ReplaceK.replaceAppsK T nd).Meets 0 entry →
    (ConLecheX86.F2.Prove.F11.G4.P3.replaceAppsEC T nd).Meets 0 entry)
  (replaceAppsK_of_rappTopCM : ∀ [XHost] (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : TierI), T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ {dm nd : Nat},
    96 ≤ nd → 144 + dm ≤ cStackSlack →
    (∀ (fe : ConLecheX86.Model.EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (σ : ConLecheX86.Model.RState),
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      x.kept.wb.toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64) →
    (∀ (fe : ConLecheX86.Model.EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (σ : ConLecheX86.Model.RState),
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      ConLecheX86.Prove.Store.DeclWordOK2 σ.store x.img.us) →
    (∀ (vi0 : ConLecheX86.Prove.Store.StoreTImg) (st0 : ConLecheX86.Model.Store) (dd : Nat),
      ConLecheX86.F2.Compose.Bridge.RappTwoWays.RappDoor (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV vi0 st0) dm dd) →
    (ConLecheX86.F2.Prove.F11.ReplaceK.replaceAppsK T nd).Meets 0 (Kraken.Labels.label! "ib_replace_apps"))
  (ib_replace_apps_meets : ∀ [XHost] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.ib_replace_apps k →
    ∀ (V : ConLecheX86.Prove.Store.Tables2) (dm : Nat), ConLecheX86.F2.Prove.F11.Rapp.RappCallees V dm →
    ∀ (dd : Nat), ConLecheX86.F2.Compose.Bridge.RappTwoWays.RappDoor V dm dd)
  (rapp_cycle_callees : ∀ [XHost] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK]
    {k_app k_lam k_pi k_let k_proj k_sort k_fvar k_lzero k_wrap k_gf : Nat},
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k_lam →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k_pi → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k_let →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_proj → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_sort k_sort →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k_fvar → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lzero k_lzero →
    XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap → XInfixAt ConLecheX86.Text.Version37.fn.st_gen_fix k_gf →
    ∀ (i0 : ConLecheX86.Prove.Store.StoreTImg) (st0 : ConLecheX86.Model.Store) {dm : Nat}, dm < 2 ^ 32 →
    ConLecheX86.F2.Prove.F11.Rapp.RappCallees (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV i0 st0) dm)
  (g4ReplaceFVarsEC_of_replaceFVarsRK : ∀ [XHost] (T : TierI) {nd : Nat} {entry : Int64},
    (replaceFVarsRK T nd).Meets 0 entry →
    (ConLecheX86.F2.Prove.F11.G4.P3.replaceFVarsEC T nd).Meets 0 entry)
  (replaceFVarsRK_of_rfvTopCM : ∀ [XHost] (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : TierI), T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ {dm nd : Nat},
    80 ≤ nd → 80 + dm ≤ cStackSlack →
    (∀ (fe : ConLecheX86.Model.EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (σ : ConLecheX86.Model.RState),
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      x.kept.wb.toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64) →
    (∀ (fe : ConLecheX86.Model.EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (σ : ConLecheX86.Model.RState),
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      ConLecheX86.Prove.Store.DeclWordOK2 σ.store x.img.us) →
    (∀ (vi0 : ConLecheX86.Prove.Store.StoreTImg) (st0 : ConLecheX86.Model.Store) (dd : Nat),
      ConLecheX86.F2.Compose.Bridge.RfvTwo.RfvDoor (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV vi0 st0) dm dd) →
    (replaceFVarsRK T nd).Meets 0 (Kraken.Labels.label! "ib_replace_fvars"))
  (ib_replace_fvars_closed_of : ∀ [XHost] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK]
    {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.ib_replace_fvars k →
    ∀ {k_app k_lam k_pi k_let k_proj k_sort k_const k_fvar k_lzero k_appn k_wrap k_gf : Nat},
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k_lam →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k_pi → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k_let →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_proj → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_sort k_sort →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_const k_const → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k_fvar →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lzero k_lzero → XInfixAt ConLecheX86.Text.Version37.fn.mk_app_n k_appn →
    XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap → XInfixAt ConLecheX86.Text.Version37.fn.st_gen_fix k_gf →
    ∀ (i0 : ConLecheX86.Prove.Store.StoreTImg) (st0 : ConLecheX86.Model.Store) (dg : Nat),
    dg + 32 < 2 ^ 64 → dg + 32 < 2 ^ 32 → ∀ (dd : Nat),
    ConLecheX86.F2.Compose.Bridge.RfvTwo.RfvDoor (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV i0 st0) (dg + 32) dd)
  (lvl_equiv_whole_of_placements_allM : ∀ [XHost]
    [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] (_V : Views)
    (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    {k_eqv k_simp k_leq k_succ k_max k_imax k_zero k_get k_put k_subst : Nat},
    XInfixAt ConLecheX86.Text.Version37.fn.lvl_equiv k_eqv → XInfixAt ConLecheX86.Text.F2.fn.lvl_simplify k_simp →
    XInfixAt ConLecheX86.F2.Prove.Lvl.Leq.leqText k_leq → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lsucc k_succ →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lmax k_max → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_limax k_imax →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lzero k_zero → XInfixAt ConLecheX86.Text.F2.fn.leqv_get k_get →
    XInfixAt ConLecheX86.Text.F2.fn.leqv_put k_put → XInfixAt ConLecheX86.Text.Version37.fn.lvl_subst_m k_subst →
    ∀ (n : Nat), (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) n).Meets 0
      (Kraken.Labels.label! "lvl_equiv"))
  (ib_check_positivity_field_of : ∀ [XHost] (T : TierI) {k : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.ib_check_positivity k →
    (ConLecheX86.F2.Prove.F11.NestN.uniKC T).Meets 0 (Kraken.Labels.label! "ib_nest_uniform") →
    (ConLecheX86.F2.Prove.F11.G2.allocIC T 0).Meets 0 (Kraken.Labels.label! "ib_alloc") →
    (ConLecheX86.F2.Prove.F11.NestN.rootC T).Meets 0 (Kraken.Labels.label! "ib_nest_root") →
    (ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK T 0).Meets 0 (Kraken.Labels.label! "st_mk_lzero") →
    (ConLecheX86.F2.Prove.Lvl.Equiv.equivK T.V ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "lvl_equiv") →
    (ConLecheX86.F2.Prove.F11.G2.absKC T 128).Meets 0 (Kraken.Labels.label! "ib_abs_ctor_sorts") →
    ∀ (nd : Nat), 192 ≤ nd →
    (ConLecheX86.F2.Prove.F11.NestN.Nctx.posC T nd).Meets 0 (Kraken.Labels.label! "ib_check_positivity"))
  (ib_block_nest_ctx_meets_room : ∀ [XHost] (T : TierI) {k : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.ib_block_nest_ctx k →
    ∀ (FA : ConLecheX86.Prove.F11.RO → BitVec 64 → ConLecheX86.Model.Ind.BlockShape → Prop)
      (nd n0 n1 n2 n3 n4 : Nat),
    max n0 (max n1 (max n2 (max n3 n4))) ≤ nd → n2 + 64 ≤ cStackSlack → n3 + 64 ≤ cStackSlack →
    (ConLecheX86.F2.Prove.F11.G2.allocIC T n0).Meets 0 (Kraken.Labels.label! "ib_alloc") →
    (ConLecheX86.F2.Prove.F11.openPisIC T n1).Meets 0 (Kraken.Labels.label! "ib_open_pis") →
    (ConLecheX86.F2.Prove.F11.Leaf.paramLevelsG T n2).Meets 0 (Kraken.Labels.label! "ib_param_levels") →
    (ConLecheX86.F2.Prove.F11.G2.flagsAtG T FA n3).Meets 0 (Kraken.Labels.label! "ib_flags_at") →
    (ConLecheX86.F2.Prove.F11.Nest.holesC T n4).Meets 0 (Kraken.Labels.label! "ib_nest_holes") →
    (ConLecheX86.F2.Prove.F11.NestN.Nctx.ctxC T FA nd).Meets 0 (Kraken.Labels.label! "ib_block_nest_ctx"))
  (openPisIC_whole_fM : ∀ [XHost]
    (_f_st_mk_app : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k →
      ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (_f_st_mk_lam : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k →
      ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (_f_st_mk_pi : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k →
      ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (_f_st_mk_bvar : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k →
      ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC.Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (_f_st_mk_let : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k →
      ConLecheX86.F2.Prove.Store.MkLet.mkLetC.Meets 0 (Kraken.Labels.label! "st_mk_let"))
    (_f_st_mk_proj : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k →
      ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (_f_walk_wrap : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k →
      ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (_f_inst_list : ∀ {T : ConLecheX86.Prove.Store.Tables2} {dm : Nat} {k k' : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.inst_list k → XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k' →
      ConLecheX86.F2.Prove.Walk.CalleesM T dm →
      (∀ dd', (ConLecheX86.F2.Prove.Walk.goMC T dm true dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_m") ∧
        (ConLecheX86.F2.Prove.Walk.GoP.goPC T dm dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_p")) →
      ∀ (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat), (ConLecheX86.F2.Prove.Walk.Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT T g) dm dd).Meets dd (Kraken.Labels.label! "inst_list"))
    (_f_st_mk_fvar : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k →
      ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] [ConLecheX86.F2.Prove.Store.MkApp.FarOK]
    (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : TierI),
    T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ {nd : Nat}, 80 ≤ nd →
    ∀ {k_op k_mf k_il k_rm k_app k_lam k_pi k_bv k_let k_pj k_ww : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.ib_open_pis k_op → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k_mf →
    XInfixAt ConLecheX86.Text.F2.fn.inst_list k_il → XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k_rm →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k_lam →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k_pi → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar k_bv →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k_let → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_pj →
    XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_ww →
    (ConLecheX86.F2.Prove.F11.openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
  (ib_inst_pis_with_c3M : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (M : LMap) {Lb : Nat}, M.Is Lb → ∀ {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : TierI),
    T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ (nd : Nat), 32 ≤ nd →
    (ConLecheX86.F2.Prove.F11.InstPis.ipwC T nd).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with"))

variable [XHost]

/-! ## 1. `ib_class_seeds` at the map's whole view -/

include replaceFVarsRK g4ReplaceAppsEC_of_replaceAppsK replaceAppsK_of_rappTopCM ib_replace_apps_meets
  rapp_cycle_callees g4ReplaceFVarsEC_of_replaceFVarsRK replaceFVarsRK_of_rfvTopCM ib_replace_fvars_closed_of in
theorem ib_class_seeds_closed_ofM [ConLecheX86.F2.Prove.Store.MkApp.FarOK] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK]
    (M : LMap) {L2 : Lim2} (LW : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_seeds k)
    {k_alloc k_ra k_rf : Nat}
    (p_ib_alloc : XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k_alloc)
    (p_ib_replace_apps : XInfixAt ConLecheX86.Text.Version37.fn.ib_replace_apps k_ra)
    (p_ib_replace_fvars : XInfixAt ConLecheX86.Text.Version37.fn.ib_replace_fvars k_rf)
    {k_app k_lam k_pi k_let k_proj k_sort k_const k_fvar k_lzero k_appn k_wrap k_gf : Nat}
    (p_st_mk_app : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app)
    (p_st_mk_lam : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k_lam)
    (p_st_mk_pi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k_pi)
    (p_st_mk_let : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k_let)
    (p_st_mk_proj : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_proj)
    (p_st_mk_sort : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_sort k_sort)
    (p_st_mk_const : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_const k_const)
    (p_st_mk_fvar : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k_fvar)
    (p_st_mk_lzero : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lzero k_lzero)
    (p_mk_app_n : XInfixAt ConLecheX86.Text.Version37.fn.mk_app_n k_appn)
    (p_walk_wrap : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap)
    (p_st_gen_fix : XInfixAt ConLecheX86.Text.Version37.fn.st_gen_fix k_gf)
    (nd : Nat) (hnd : 96 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.G4.P3.ClassSeeds.seedsC T L nd).Meets 0
      (Kraken.Labels.label! "ib_class_seeds") := by
  have h64 : 0 + 32 < 2 ^ 64 := by decide
  have h32 : 0 + 32 < 2 ^ 32 := by decide
  have hsA : 144 + (0 + 32) ≤ cStackSlack := by unfold cStackSlack; lia
  have hsF : 80 + (0 + 32) ≤ cStackSlack := by unfold cStackSlack; lia
  have hra : (ConLecheX86.F2.Prove.F11.G4.P3.replaceAppsEC T nd).Meets 0
      (Kraken.Labels.label! "ib_replace_apps") :=
    g4ReplaceAppsEC_of_replaceAppsK T
      (replaceAppsK_of_rappTopCM M LW T hV (dm := 0 + 32) hnd hsA
        (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M LW)
        (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M LW)
        (fun vi0 st0 dd => ib_replace_apps_meets p_ib_replace_apps
          (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV vi0 st0) (0 + 32)
          (rapp_cycle_callees
            p_st_mk_app p_st_mk_lam p_st_mk_pi p_st_mk_let p_st_mk_proj p_st_mk_sort p_st_mk_fvar
            p_st_mk_lzero p_walk_wrap p_st_gen_fix vi0 st0 h32) dd))
  have hrf : (ConLecheX86.F2.Prove.F11.G4.P3.replaceFVarsEC T nd).Meets 0
      (Kraken.Labels.label! "ib_replace_fvars") :=
    g4ReplaceFVarsEC_of_replaceFVarsRK T
      (replaceFVarsRK_of_rfvTopCM M LW T hV (dm := 0 + 32) (by lia) hsF
        (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M LW)
        (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M LW)
        (fun vi0 st0 dd => ib_replace_fvars_closed_of
          p_ib_replace_fvars p_st_mk_app p_st_mk_lam p_st_mk_pi p_st_mk_let p_st_mk_proj p_st_mk_sort
          p_st_mk_const p_st_mk_fvar p_st_mk_lzero p_mk_app_n p_walk_wrap p_st_gen_fix vi0 st0 0 h64 h32 dd))
  exact ConLecheX86.F2.Prove.F11.G4.P3.ClassSeedsProof.ib_class_seeds_meets T hk nd L T.cells_noRO
    (ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 p_ib_alloc) hra hrf

include replaceFVarsRK g4ReplaceAppsEC_of_replaceAppsK replaceAppsK_of_rappTopCM ib_replace_apps_meets
  rapp_cycle_callees g4ReplaceFVarsEC_of_replaceFVarsRK replaceFVarsRK_of_rfvTopCM
  ib_replace_fvars_closed_of in
theorem ib_class_seeds_c3M
    [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (M : LMap) {L2 : Lim2} (LW : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) (hnd : 96 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.G4.P3.ClassSeeds.seedsC T L nd).Meets 0
      (Kraken.Labels.label! "ib_class_seeds") := by
  obtain ⟨_, p_seeds⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Values.StepSeeds.c3_seeds
  obtain ⟨_, p_alloc⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Values.StepSeeds.c3_alloc
  obtain ⟨_, p_ra⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Values.StepSeeds.c3_replace_apps
  obtain ⟨_, p_rf⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Values.StepSeeds.c3_replace_fvars
  obtain ⟨_, p_app⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Values.StepSeeds.c3_mk_app
  obtain ⟨_, p_lam⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Values.StepSeeds.c3_mk_lam
  obtain ⟨_, p_pi⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Values.StepSeeds.c3_mk_pi
  obtain ⟨_, p_let⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Values.StepSeeds.c3_mk_let
  obtain ⟨_, p_proj⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Values.StepSeeds.c3_mk_proj
  obtain ⟨_, p_sort⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Values.StepSeeds.c3_mk_sort
  obtain ⟨_, p_const⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Values.StepSeeds.c3_mk_const
  obtain ⟨_, p_fvar⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Values.StepSeeds.c3_mk_fvar
  obtain ⟨_, p_lzero⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Values.StepSeeds.c3_mk_lzero
  obtain ⟨_, p_appn⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Values.StepSeeds.c3_mk_app_n
  obtain ⟨_, p_wrap⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Values.StepSeeds.c3_walk_wrap
  obtain ⟨_, p_gf⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Values.StepSeeds.c3_gen_fix
  exact ib_class_seeds_closed_ofM replaceFVarsRK g4ReplaceAppsEC_of_replaceAppsK replaceAppsK_of_rappTopCM
    ib_replace_apps_meets rapp_cycle_callees g4ReplaceFVarsEC_of_replaceFVarsRK replaceFVarsRK_of_rfvTopCM
    ib_replace_fvars_closed_of
    M LW T hV L p_seeds p_alloc p_ra p_rf p_app p_lam p_pi p_let p_proj p_sort p_const p_fvar p_lzero
    p_appn p_wrap p_gf nd hnd

/-! ## 2. `ib_check_positivity` at the map's whole view -/

include lvl_equiv_whole_of_placements_allM ib_check_positivity_field_of in
theorem pos_c3_ofM
    [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (M : LMap) (V : Views) (T : TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
    (huni : (ConLecheX86.F2.Prove.F11.NestN.uniKC T).Meets 0 (Kraken.Labels.label! "ib_nest_uniform"))
    (hroot : (ConLecheX86.F2.Prove.F11.NestN.rootC T).Meets 0 (Kraken.Labels.label! "ib_nest_root"))
    (hab : (ConLecheX86.F2.Prove.F11.G2.absKC T 128).Meets 0 (Kraken.Labels.label! "ib_abs_ctor_sorts"))
    (nd : Nat) (h192 : 192 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.NestN.Nctx.posC T nd).Meets 0
      (Kraken.Labels.label! "ib_check_positivity") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_ib_check_positivity
  obtain ⟨_, hal⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_ib_alloc
  obtain ⟨_, hkz⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lzero
  obtain ⟨_, hgf⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  have heq : (ConLecheX86.F2.Prove.Lvl.Equiv.equivK T.V ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "lvl_equiv") := by
    obtain ⟨_, h_eqv⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3_lvl_equiv
    obtain ⟨_, h_simp⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3_lvl_simplify
    obtain ⟨_, h_leq⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3_lvl_leq
    obtain ⟨_, h_succ⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lsucc
    obtain ⟨_, h_max⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lmax
    obtain ⟨_, h_imax⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3_st_mk_limax
    obtain ⟨_, h_zero⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lzero
    obtain ⟨_, h_get⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3_leqv_get
    obtain ⟨_, h_put⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3_leqv_put
    obtain ⟨_, h_subst⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3_lvl_subst_m
    rw [hV]
    exact ConLecheX86.F2.Compose.Bridge.equivK_of_lvlEquivC
      (lvl_equiv_whole_of_placements_allM V M V.WL
        h_eqv h_simp h_leq h_succ h_max h_imax h_zero h_get h_put h_subst
        ConLecheX86.Prove.F7.fuelTop)
  exact ib_check_positivity_field_of T hk huni
    (ConLecheX86.F2.Compose.Bridge.allocIC_of_ibAllocC T 0
      (ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 hal))
    hroot
    (ConLecheX86.F2.Compose.Bridge.MakerKM.mkLZeroK_of_mkLZeroCM M V.WL T hV 0 (Nat.le_refl 0)
      (ConLecheX86.F2.Prove.F10.Mk0.st_mk_lzero_meets hkz
        (ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 hgf)))
    heq hab nd h192

include lvl_equiv_whole_of_placements_allM ib_check_positivity_field_of in
/-- **The same at `TierM.tierOfM M V`**: the view tie is `rfl` there. -/
theorem pos_tierOfM
    [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (M : LMap) (V : Views)
    (huni : (ConLecheX86.F2.Prove.F11.NestN.uniKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
      (Kraken.Labels.label! "ib_nest_uniform"))
    (hroot : (ConLecheX86.F2.Prove.F11.NestN.rootC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)).Meets 0
      (Kraken.Labels.label! "ib_nest_root"))
    (hab : (ConLecheX86.F2.Prove.F11.G2.absKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 128).Meets 0
      (Kraken.Labels.label! "ib_abs_ctor_sorts"))
    (nd : Nat) (h192 : 192 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.NestN.Nctx.posC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
      (Kraken.Labels.label! "ib_check_positivity") :=
  pos_c3_ofM lvl_equiv_whole_of_placements_allM ib_check_positivity_field_of
    M V (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
    (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL) huni hroot hab nd h192

/-! ## 3. `ib_block_nest_ctx` at the map's whole view -/

include ib_block_nest_ctx_meets_room openPisIC_whole_fM in
theorem ctxC_c3M
    [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (M : LMap) (V : Views) (T : TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
    (hip : (ConLecheX86.F2.Prove.F11.InstPis.ipwC T 32).Meets 0
      (Kraken.Labels.label! "ib_inst_pis_with"))
    (nd : Nat) (h128 : 128 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.NestN.Nctx.ctxC T
        ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0
      (Kraken.Labels.label! "ib_block_nest_ctx") := by
  obtain ⟨_, h_nx⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_ib_block_nest_ctx
  obtain ⟨_, h_al⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_ib_alloc
  obtain ⟨_, h_fl⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_ib_flags_at
  have hal : ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") :=
    ConLecheX86.F2.Compose.Closed.ib_alloc_closed h_al
  obtain ⟨_, h_gf⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  obtain ⟨_, h_mf0⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_fvar
  have hmf : (ConLecheX86.F2.Prove.F7.mkFVarK T.V 0).Meets 0 (Kraken.Labels.label! "st_mk_fvar") := by
    rw [hV]
    exact ConLecheX86.F2.Compose.Bridge.MakerKnotM.mkFVarK_of_mkFVarCM M V.WL
      (ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_d10 h_mf0 h_gf) 0
  have hpl : (ConLecheX86.F2.Prove.F11.Leaf.paramLevelsG T 24).Meets 0
      (Kraken.Labels.label! "ib_param_levels") := by
    obtain ⟨_, h_pl⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3_ib_param_levels
    exact ConLecheX86.F2.Compose.Values.ParamLevelsM.paramLevels_c16 (ro := ConLecheX86.Text.Version37.rodata)
      T h_pl hV 24 (by lia)
  have hho : (ConLecheX86.F2.Prove.F11.Nest.holesC T 128).Meets 0 (Kraken.Labels.label! "ib_nest_holes") := by
    obtain ⟨_, h_nh⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
      ConLecheX86.F2.Compose.Placed3.inf3_ib_nest_holes
    exact ConLecheX86.F2.Prove.F11.Nest.HolesAtF2.ib_nest_holes_meets h_nh T 128 32 0 (by lia) hal hip hmf
  obtain ⟨_, h_op⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_ib_open_pis
  obtain ⟨_, h_il⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_inst_list
  obtain ⟨_, h_rm⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  obtain ⟨_, h_app⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, h_lam⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, h_pi⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, h_bv⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, h_let⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, h_pj⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, h_ww⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  refine ib_block_nest_ctx_meets_room T h_nx
    ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd 0 80 24 0 128 (by lia) (by decide) (by decide)
    (ConLecheX86.F2.Compose.Bridge.allocIC_of_ibAllocC T 0 hal)
    ?_
    hpl
    (ConLecheX86.F2.Prove.F11.Iota.FlagsAt.flagsAtG_meets_checker2 T 0 h_fl)
    hho
  exact openPisIC_whole_fM
    (fun hk => ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 hk)
    (fun hk => ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets hk)
    (fun hk => ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets hk)
    (fun hk => ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 hk)
    (fun hk => ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 hk)
    (fun hk => ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 hk)
    (fun hk => ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn hk)
    (fun hk hr cal hgo g dd => ConLecheX86.F2.Prove.F5.InstList.inst_list_meets_text hk hr cal hgo g dd)
    (fun hk => ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_d10 hk h_gf)
    M V.WL T hV (Nat.le_refl 80) h_op h_mf0 h_il h_rm h_app h_lam h_pi h_bv h_let h_pj h_ww

/-! ### `ctxC` with `ib_inst_pis_with` cited -/

include ib_block_nest_ctx_meets_room openPisIC_whole_fM ib_inst_pis_with_c3M in
theorem ctxC_c3M_closed
    [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (M : LMap) {Lb : Nat} (hM : M.Is Lb) (V : Views) (T : TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (nd : Nat) (h128 : 128 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.NestN.Nctx.ctxC T
        ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0
      (Kraken.Labels.label! "ib_block_nest_ctx") :=
  ctxC_c3M ib_block_nest_ctx_meets_room openPisIC_whole_fM M V T hV
    (ib_inst_pis_with_c3M M hM V.WL T hV 32 (by lia)) nd h128

end ConLecheX86.F2.Compose.Supply.CbPsPortsM
