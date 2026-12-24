import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Closed.st_mk_lam
import ConLecheX86.F2.Compose.Closed.st_mk_pi
import ConLecheX86.F2.Compose.Closed.PartC3
import ConLecheX86.F2.Compose.Supply.StepWalk
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Bridge.LeafReadersB
import ConLecheX86.F2.Compose.Bridge.PartMakerLeafM
import ConLecheX86.F2.Compose.Bridge.LeafAbsMapM
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Compose.Bridge.LeafAbsMapMText
import ConLecheX86.F2.Compose.Supply.WalkCallees
import ConLecheX86.F2.Compose.Supply.ZeroWordsText

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model (knotFuel Lim2)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F11 (TierI)

namespace ConLecheX86.F2.Compose.Closed.FkcC3M

theorem fkc_c3M_tier (M : LMap) {Lb : Nat} (hM : M.Is Lb) {ro : Program}
    (ib_family_key_checks_field : ∀ [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {k : Nat},
      XInfixAt ConLecheX86.Text.Version26.fn.ib_family_key_checks k → ∀ (c : Nat),
      (∀ (fe : ConLecheX86.Model.EnvV) (st : ConLecheX86.Model.Store) img (e : T.V.Env),
          T.V.envOK fe st img e →
            ∀ (n : ConLecheX86.Model.Handle) (ci : ConLecheX86.Model.CInfoH),
              ConLecheX86.Model.EnvV.findV st fe n = Option.some ci → (st.decodeE ci.cv.type).isSome = Bool.true) →
      ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find") →
      (∀ (mode : ConLeche.CheckMode),
          (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK T mode L c).Meets 0 (Kraken.Labels.label! "ib_family_telescope")) →
      (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L c).Meets 0 (Kraken.Labels.label! "inst_lparams") →
      (ConLecheX86.F2.Prove.F7.inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer") →
      (ConLecheX86.F2.Prove.F7.defeqC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "defeq") →
      (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m") →
      ∀ (nd : Nat), 96 + c ≤ nd →
        (ConLecheX86.F2.Prove.F11.Leaf.fkcC T nd).Meets 0 (Kraken.Labels.label! "ib_family_key_checks"))
    (found_types_of_withEnv : ∀ [XHost] (W : ConLecheX86.F2.Prove.F7.KView) {fe : ConLecheX86.Model.EnvV}
      {st : ConLecheX86.Model.Store} {img} {e : W.withEnv.Env},
      W.withEnv.envOK fe st img e →
        ∀ (n : ConLecheX86.Model.Handle) (ci : ConLecheX86.Model.CInfoH),
          ConLecheX86.Model.EnvV.findV st fe n = Option.some ci → (st.decodeE ci.cv.type).isSome = Bool.true)
    (env_find_closed : ∀ [XHost] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.env_find k →
      ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (st_mk_app_closed : ∀ [XHost] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] {k : Nat}, XInfixAt ConLecheX86.Text.Version26.fn.st_mk_app k →
      ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (st_mk_let_closed : ∀ [XHost] {k : Nat}, XInfixAt ConLecheX86.Text.Version26.fn.st_mk_let k →
      ConLecheX86.F2.Prove.Store.MkLet.mkLetC.Meets 0 (Kraken.Labels.label! "st_mk_let"))
    (st_mk_proj_closed : ∀ [XHost] {k : Nat}, XInfixAt ConLecheX86.Text.Version26.fn.st_mk_proj k →
      ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (st_mk_bvar_closed : ∀ [XHost] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.st_mk_bvar k →
      ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC.Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (walk_wrap_closed : ∀ [XHost] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k →
      ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (st_mk_fvar_closed : ∀ [XHost] {code ro : Program} [HostOf code ro],
      ConLecheX86.Text.Version26.fn.st_gen_fix <:+: code → ∀ {k : Nat},
        XInfixAt ConLecheX86.Text.Version26.fn.st_mk_fvar k →
          ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (st_mk_sort_closed : ∀ [XHost] {code ro : Program} [HostOf code ro],
      ConLecheX86.Text.Version26.fn.st_gen_fix <:+: code → ∀ {k : Nat},
        XInfixAt ConLecheX86.Text.Version26.fn.st_mk_sort k →
          ConLecheX86.F2.Prove.Store.MkSort.mkSortC.Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (inst1C_plainM_of_callees : ∀ [XHost] {M : LMap} {Lb : Nat}, M.Is Lb →
      ∀ {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : TierI),
        T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L →
        (∀ (fe : ConLecheX86.Model.EnvV)
            (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
            (σ : ConLecheX86.Model.RState),
            ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
              ConLecheX86.Prove.Store.DeclWordOK2 σ.store x.img.us) →
        ∀ {nd dm : Nat}, 32 ≤ nd → 720 + dm ≤ ConLecheX86.Prove.F7.cStackSlack →
          (∀ (st0 : ConLecheX86.Model.Store) (i0 : ConLecheX86.Prove.Store.StoreTImg),
              ConLecheX86.F2.Prove.Walk.CalleesM
                (ConLecheX86.F2.Compose.Bridge.freshT
                  (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) st0) dm) →
          ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version26.fn.inst_rev_m k →
            (ConLecheX86.F2.Prove.F11.Dread.inst1C T nd).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (instLPXK_of_native_dw : ∀ [XHost] (M : LMap) {L2 : Lim2} (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2)
      (T : TierI), T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw →
        ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {nd : Nat}, 32 ≤ nd →
          (∀ (i0 : ConLecheX86.Prove.Store.StoreTImg),
              (ConLecheX86.F2.Prove.F5c.ilpC
                (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))).Meets 0
                  (Kraken.Labels.label! "inst_lparams")) →
            (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L nd).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (famTele_c3M : ∀ (M : LMap) (V : Views) [XHost] [HostOf ConLecheX86.Text.Version26.code ro]
      (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (nd : Nat),
      112 ≤ nd →
      (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K knotFuel).Meets 0 (Kraken.Labels.label! "whnf") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) (80 - 48)).Meets 0
        (Kraken.Labels.label! "st_mk_fvar") →
      (ConLecheX86.F2.Prove.F11.Leaf.inst1IK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) (80 - 48)).Meets 0
        (Kraken.Labels.label! "inst1_m") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkSortK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 80).Meets 0
        (Kraken.Labels.label! "st_mk_sort") →
      (ConLecheX86.F2.Prove.F11.Leaf.mkPiK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 16).Meets 0
        (Kraken.Labels.label! "st_mk_pi") →
      (ConLecheX86.F2.Prove.F11.Leaf.absRangeK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 16).Meets 0
        (Kraken.Labels.label! "abs_range") →
      ∀ (mode : ConLeche.CheckMode),
        (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode L nd).Meets 0
          (Kraken.Labels.label! "ib_family_telescope"))
    (leafMkFVarIK_of_mkFVarCM : ∀ [XHost] (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
      (T : TierI), T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ {entry : Int64},
        ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 entry →
          ∀ (nd : Nat), (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T nd).Meets 0 entry)
    (PartC3_callees : ConLecheX86.F2.Compose.Closed.PartC3.Callees)
    [XHost] [HostOf ConLecheX86.Text.Version26.code ro]
    (V : Views) (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V)
    (hwh : (ConLecheX86.F2.Prove.F7.whnfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K knotFuel).Meets 0 (Kraken.Labels.label! "whnf"))
    (hin : (ConLecheX86.F2.Prove.F7.inferC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hdq : (ConLecheX86.F2.Prove.F7.defeqC (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V).K knotFuel).Meets 0 (Kraken.Labels.label! "defeq")) :
    ∀ nd : Nat, 208 ≤ nd →
      (ConLecheX86.F2.Prove.F11.Leaf.fkcC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "ib_family_key_checks") := by
  intro nd hnd
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨_, h_kc⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Fam1_ib_family_key_checks
  obtain ⟨_, h_ef⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_G6a1_env_find
  obtain ⟨_, h_ms⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_sort
  obtain ⟨_, h_fv⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_fvar
  obtain ⟨_, h_app⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
  obtain ⟨_, h_bvar⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_bvar
  obtain ⟨_, h_lam⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_lam
  obtain ⟨_, h_pi⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_pi
  obtain ⟨_, h_let⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_let
  obtain ⟨_, h_proj⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj
  obtain ⟨_, h_wrap⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  obtain ⟨_, h_ir⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  obtain ⟨_, h_ar⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Checker2_abs_range
  have hcal : ∀ st0 i0, ConLecheX86.F2.Prove.Walk.CalleesM
      (ConLecheX86.F2.Compose.Bridge.freshT
        (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) st0) 16 :=
    fun st0 i0 => ConLecheX86.F2.Compose.Supply.StepWalk.calleesM_wk h_app h_lam h_pi h_bvar h_let h_proj h_wrap i0 st0
  have hi1 : ∀ c : Nat, 32 ≤ c →
      (ConLecheX86.F2.Prove.F11.Leaf.inst1IK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) c).Meets 0
        (Kraken.Labels.label! "inst1_m") := by
    intro c hc
    exact ConLecheX86.F2.Compose.Bridge.LeafReadersB.leafInst1IK_of_inst1C _
      (inst1C_plainM_of_callees hM V.WL
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V) rfl
        (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M V.WL) hc
        (by simp only [ConLecheX86.Prove.F7.cStackSlack]; omega) hcal h_ir)
  have hil : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) EL 112).Meets 0
      (Kraken.Labels.label! "inst_lparams") :=
    instLPXK_of_native_dw M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) rfl EL (by omega)
      (fun i0 => ConLecheX86.F2.Compose.Closed.PartC3.inst_lparams_c3 PartC3_callees (ro := ro) i0)
  have hft : ∀ mode, (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode EL
      112).Meets 0 (Kraken.Labels.label! "ib_family_telescope") :=
    famTele_c3M M V EL 112 (Nat.le_refl 112) hwh
      (leafMkFVarIK_of_mkFVarCM M V.WL (ConLecheX86.F2.Compose.TierM.tierOfMR M V) rfl
        (st_mk_fvar_closed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_gen_fix h_fv) (80 - 48))
      (hi1 (80 - 48) (by omega))
      (ConLecheX86.F2.Compose.Bridge.MakerKnot.MLM.leafMkSortK_of_mkSortCM M V.WL
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V) rfl
        (st_mk_sort_closed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_gen_fix h_ms) 80)
      (ConLecheX86.F2.Compose.Bridge.LeafMakersA.MLM.leafMkPiK_of_mkPiCM M V.WL
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V) rfl
        (ConLecheX86.F2.Compose.Closed.st_mk_pi_closed h_pi) 16)
      (ConLecheX86.F2.Compose.Bridge.LeafAbsMapM.leafAbsRangeK_checker2M M V.WL
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V) rfl h_ar 16 (by omega)
        h_app h_lam h_pi h_bvar h_let h_proj h_wrap)
  exact ib_family_key_checks_field (ConLecheX86.F2.Compose.TierM.tierOfMR M V) EL h_kc 112
    (fun _ _ _ _ h n ci hf => found_types_of_withEnv _ h n ci hf)
    (env_find_closed h_ef) hft hil hin hdq (hi1 112 (by omega)) nd (by omega)

end ConLecheX86.F2.Compose.Closed.FkcC3M
