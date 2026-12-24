import ConLecheX86.F2.Compose.Bridge.RfvDoor
import ConLecheX86.F2.Compose.Bridge.FvarDoor
import ConLecheX86.F2.Compose.Supply.ZeroWordsText
import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.G4.P4PinClose
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpecX
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.NestOccC
import ConLecheX86.F2.Prove.F11.InstPisWithEnv
import ConLecheX86.F2.Prove.F11.G0.FvarRange
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.F5c.LiftIlpXPlain
import ConLecheX86.F2.Prove.F5c.IlpXM
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Placed3.Labels6
import ConLecheX86.F2.Compose.Bridge.KnotTieM
import ConLecheX86.F2.Compose.Bridge.PartMakerLeafM
import ConLecheX86.F2.Compose.Bridge.MakerAppM
import ConLecheX86.F2.Compose.Bridge.FoundLiveW
import ConLecheX86.F2.Compose.Bridge.FvarRangeKM
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.F2.Compose.Bridge.KeptLbvM
import ConLecheX86.F2.Compose.Bridge.LbvViewOf
import ConLecheX86.F2.Compose.Bridge.LvlEquivK
import ConLecheX86.F2.Compose.BridgeF4
import ConLecheX86.F2.Compose.Closed.st_mk_const
import ConLecheX86.F2.Compose.Closed.PartC3
import ConLecheX86.F2.Compose.Closed.StripC3
import ConLecheX86.F2.Compose.Closed.FkcC3M
import ConLecheX86.F2.Compose.Closed.NestShareM
import ConLecheX86.F2.Compose.Closed.Part293
import ConLecheX86.F2.Compose.Closed.CbcXMR
import ConLecheX86.F2.Compose.Closed.ib_target_major_of
import ConLecheX86.F2.Compose.Closed.env_find
import ConLecheX86.F2.Compose.Closed.st_mk_app
import ConLecheX86.F2.Compose.Closed.st_mk_let
import ConLecheX86.F2.Compose.Closed.st_mk_proj
import ConLecheX86.F2.Compose.Closed.st_mk_bvar
import ConLecheX86.F2.Compose.Closed.walk_wrap
import ConLecheX86.F2.Compose.Closed.st_mk_fvar
import ConLecheX86.F2.Compose.Closed.st_mk_sort
import ConLecheX86.F2.Compose.Supply.PartSlots
import ConLecheX86.F2.Compose.Bridge.SFitWholeM
import ConLecheX86.F2.Prove.F11.Nest.Container
import ConLecheX86.F2.Prove.F5c.LiftCtyM
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Compose.Closed.Part137
import ConLecheX86.F2.Compose.Closed.FamTeleMDis
import ConLecheX86.F2.Compose.Closed.FamTeleMDis2
import ConLecheX86.F2.Compose.Closed.ClassReadM
import ConLecheX86.F2.Prove.F11.G4T.MajorOfFinal
import ConLecheX86.F2.Compose.Closed.Part261b
import ConLecheX86.F2.Compose.Supply.Part228
import ConLecheX86.F2.Compose.Closed.ib_target_k53M
import ConLecheX86.F2.Compose.Closed.C3Closed
import ConLecheX86.F2.Compose.Bridge.B11ChunkH2
import ConLecheX86.F2.Compose.Supply.LvlSubstKSupply
import ConLecheX86.F2.Compose.Closed.CbcXM
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Compose.Closed.ClassReadMText

open Kraken.X64

set_option autoImplicit false

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Model (knotFuel Lim2)
open ConLecheX86.F2.Prove.F11 (TierI)

namespace ConLecheX86.F2.Compose.Closed.MjECM

local notation "TM" => ConLecheX86.F2.Compose.TierM.tierOfMR

/-- **The producers this file takes as hypotheses**, at the host and `ro` of the theorems. -/
structure Callees (ro : Program) : Prop where
  fkc_ib_family_key_checks_field : ∀ [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {k : Nat},
      XInfixAt ConLecheX86.Text.Version37.fn.ib_family_key_checks k → ∀ (c : Nat),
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
        (ConLecheX86.F2.Prove.F11.Leaf.fkcC T nd).Meets 0 (Kraken.Labels.label! "ib_family_key_checks")
  fkc_found_types_of_withEnv : ∀ [XHost] (W : ConLecheX86.F2.Prove.F7.KView) {fe : ConLecheX86.Model.EnvV}
      {st : ConLecheX86.Model.Store} {img} {e : W.withEnv.Env},
      W.withEnv.envOK fe st img e →
        ∀ (n : ConLecheX86.Model.Handle) (ci : ConLecheX86.Model.CInfoH),
          ConLecheX86.Model.EnvV.findV st fe n = Option.some ci → (st.decodeE ci.cv.type).isSome = Bool.true
  fkc_famTele_c3M : ∀ (M : LMap) (V : Views) [XHost] [HostOf ConLecheX86.Text.Version37.code ro]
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
      (ConLecheX86.F2.Prove.F11.Leaf.mkPiK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 112).Meets 0
        (Kraken.Labels.label! "st_mk_pi") →
      (ConLecheX86.F2.Prove.F11.Leaf.absRangeK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 112).Meets 0
        (Kraken.Labels.label! "abs_range") →
      ∀ (mode : ConLeche.CheckMode),
        (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode L nd).Meets 0
          (Kraken.Labels.label! "ib_family_telescope")
  fkc_leafMkFVarIK_of_mkFVarCM : ∀ [XHost] (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
      (T : TierI), T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ {entry : Int64},
        ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 entry →
          ∀ (nd : Nat), (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T nd).Meets 0 entry
  nestOccRK : ∀ [XHost] (M : LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI), T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L →
    ∀ {nd : Nat}, 96 ≤ nd →
    (∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ,
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
        x.kept.wb.toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64) →
    ∀ {entry : Int64}, ConLecheX86.F2.Prove.F11.nestOccK.Meets 0 entry →
      (ConLecheX86.F2.Prove.F11.nestOccRK T nd).Meets 0 entry
  famTele : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] {M : LMap} {Lb : Nat}, M.Is Lb → ∀ {L2 : ConLecheX86.Model.Lim2}
    (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
    T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M Lw →
    ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat), 112 ≤ nd →
    (ConLecheX86.F2.Prove.F7.whnfC T.V T.K ConLecheX86.Model.knotFuel).Meets 0 (Kraken.Labels.label! "whnf") →
    ∀ mode : ConLeche.CheckMode,
      (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK T mode L nd).Meets 0 (Kraken.Labels.label! "ib_family_telescope")
  ipw : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) {Lb : Nat}, M.Is Lb → ∀ (V : Views) (T : ConLecheX86.F2.Prove.F11.TierI),
    T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL → ∀ (nd : Nat), 32 ≤ nd →
      (ConLecheX86.F2.Prove.F11.InstPis.ipwEC T nd).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with")
  outsideInst : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (T : ConLecheX86.F2.Prove.F11.TierI) (mode : ConLeche.CheckMode) (nF nI nP : Nat)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V),
    ConLecheX86.F2.Prove.F11.G4T.FSpec.FoundLive T.V →
    (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK T mode L nF).Meets 0 (Kraken.Labels.label! "ib_family_telescope") →
    (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L nI).Meets 0 (Kraken.Labels.label! "inst_lparams") →
    (ConLecheX86.F2.Prove.F11.InstPis.ipwEC T nP).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with") →
      (ConLecheX86.F2.Prove.F11.G4T.FSpec.outsideInstC T mode nF nI nP).Meets 0
        (Kraken.Labels.label! "ib_target_outside_inst")
  lvlEquiv : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    {k_eqv k_simp k_leq k_succ k_max k_imax k_zero k_get k_put k_subst : Nat},
    XInfixAt ConLecheX86.Text.Version37.fn.lvl_equiv k_eqv → XInfixAt ConLecheX86.Text.F2.fn.lvl_simplify k_simp →
    XInfixAt ConLecheX86.F2.Prove.Lvl.Leq.leqText k_leq → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lsucc k_succ →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lmax k_max → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_limax k_imax →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lzero k_zero → XInfixAt ConLecheX86.Text.F2.fn.leqv_get k_get →
    XInfixAt ConLecheX86.Text.F2.fn.leqv_put k_put → XInfixAt ConLecheX86.Text.Version37.fn.lvl_subst_m k_subst →
    ∀ (n : Nat), (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) n).Meets 0
      (Kraken.Labels.label! "lvl_equiv")
  mo_major_of_meets_final : ∀ [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_target_major_of k →
      ∀ (nd nN nH nL nF nI nP nR nO : Nat),
      128 ≤ nd → 112 + nN ≤ nd → 112 + nH ≤ nd → 112 + nL ≤ nd → 112 + nR ≤ nd → 112 + nO ≤ nd →
      112 + (64 + max nF (max nI (nP + 48))) ≤ nd →
      ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.QuotSlot T.V →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len") →
      ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill") →
      (ConLecheX86.F2.Prove.F11.Nest.nestContainerC T L nN).Meets 0 (Kraken.Labels.label! "ib_nest_container") →
      (ConLecheX86.F2.Prove.F11.hlbInK T nH).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in") →
      (ConLecheX86.F2.Prove.F11.fvarRangeK T nR).Meets 0 (Kraken.Labels.label! "ib_fvar_range") →
      (ConLecheX86.F2.Prove.F11.nestOccRK T nO).Meets 0 (Kraken.Labels.label! "ib_nest_occ") →
      (∀ mode, (ConLecheX86.F2.Prove.F11.G4T.FSpec.outsideInstC T mode nF nI nP).Meets 0
        (Kraken.Labels.label! "ib_target_outside_inst")) →
      (ConLecheX86.F2.Prove.F11.lvlEquivK T nL).Meets 0 (Kraken.Labels.label! "lvl_equiv") →
      (ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.majorOfC T L nd).Meets 0
        (Kraken.Labels.label! "ib_target_major_of")
  w108 : ConLecheX86.F2.Compose.Closed.PartC3.Callees
  cb_cbcX_ofM : ∀ (V : ConLecheX86.F2.Compose.Views), ∀ (M : LMap), ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro],
      (∀ nd : Nat, 432 ≤ nd →
        (ConLecheX86.F2.Prove.F11.Dread.readC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
          (Kraken.Labels.label! "ib_class_read")) →
      (∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (nd : Nat),
        432 ≤ nd →
        (ConLecheX86.F2.Prove.F11.G4.P4.mjEC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L nd).Meets 0
          (Kraken.Labels.label! "ib_class_majors")) →
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V) (nd : Nat),
        432 ≤ nd →
        (ConLecheX86.F2.Prove.F11.G4.P4.cbcXC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) L (nd + 96)).Meets 0
          (Kraken.Labels.label! "ib_check_block_classes")
  cb_ib_class_read_tierM_of : ∀ (V : ConLecheX86.F2.Compose.Views), ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro]
      (M : LMap) {Lb : Nat}, M.Is Lb →
      ConLecheX86.F2.Compose.Bridge.TGen (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) →
      ∀ {nd : Nat}, 432 ≤ nd →
      (ConLecheX86.F2.Prove.F11.Dread.readC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0
        (Kraken.Labels.label! "ib_class_read")

theorem mjEC_c3M {ro : Program} (M : LMap) {Lb : Nat} (hM : M.Is Lb) (V : Views) [XHost]
    [HostOf ConLecheX86.Text.Version37.code ro] (H : Callees ro)
    (F : ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL) :
    ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (TM M V).V) (nd : Nat), 432 ≤ nd →
      (ConLecheX86.F2.Prove.F11.G4.P4.mjEC (TM M V) L nd).Meets 0
        (Kraken.Labels.label! "ib_class_majors") := by
  intro EL nd hnd
  have hV : (TM M V).V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL :=
    ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11Gen1_ib_class_majors
  obtain ⟨_, h_mc⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_const
  obtain ⟨_, h_app⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
  obtain ⟨_, h_mo⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G4T1_ib_target_major_of
  obtain ⟨_, h_fr⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_fvar_range
  obtain ⟨_, h_ww⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  obtain ⟨_, h_no⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11Walk1_ib_nest_occ
  obtain ⟨_, h_eqv⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Lvl1_lvl_equiv
  obtain ⟨_, h_simp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Lvl1_lvl_simplify
  obtain ⟨_, h_leq⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Lvl1_lvl_leq
  obtain ⟨_, h_subst⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_lvl_subst_m
  obtain ⟨_, h_succ⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lsucc
  obtain ⟨_, h_max⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lmax
  obtain ⟨_, h_imax⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_limax
  obtain ⟨_, h_zero⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lzero
  obtain ⟨_, h_get⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F8BMemo1_leqv_get
  obtain ⟨_, h_put⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F8BMemo1_leqv_put
  have hwh := ConLecheX86.F2.Compose.KnotM.whnfMeetsM M V.WL F ConLecheX86.Model.knotFuel
  have hinK := ConLecheX86.F2.Compose.KnotM.inferMeetsM M V.WL F ConLecheX86.Model.knotFuel
  have hdqK := ConLecheX86.F2.Compose.KnotM.defeqMeetsM M V.WL F ConLecheX86.Model.knotFuel
  have hconst : (ConLecheX86.F2.Prove.F11.mkConstK (TM M V) nd).Meets 0 (Kraken.Labels.label! "st_mk_const") :=
    ConLecheX86.F2.Compose.Bridge.MakerKnot.MLM.mkConstK_wholeM M V.WL (TM M V) hV
      (ConLecheX86.F2.Compose.Closed.st_mk_const_closed (ro := ro)
        ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_gen_fix h_mc) nd
  have happ : (ConLecheX86.F2.Prove.F7.mkAppK (TM M V).V nd).Meets 0 (Kraken.Labels.label! "st_mk_app") :=
    ConLecheX86.F2.Compose.Bridge.MakerAppM.mkAppK_of_mkAppCM M V.WL
      (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 h_app) nd
  have hinf : (ConLecheX86.F2.Prove.F7.inferC (TM M V).V (TM M V).K ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "infer") :=
    ConLecheX86.F2.Compose.KnotM.inferMeetsM M V.WL F ConLecheX86.Prove.F7.fuelTop
  have hfkc : (ConLecheX86.F2.Prove.F11.Leaf.fkcC (TM M V) nd).Meets 0
      (Kraken.Labels.label! "ib_family_key_checks") :=
    ConLecheX86.F2.Compose.Closed.FkcC3M.fkc_c3M_tier M hM (ro := ro)
      (ib_family_key_checks_field := H.fkc_ib_family_key_checks_field)
      (found_types_of_withEnv := H.fkc_found_types_of_withEnv)
      (env_find_closed := fun hk => ConLecheX86.F2.Compose.Closed.env_find_closed hk)
      (st_mk_app_closed := fun hk => ConLecheX86.F2.Compose.Closed.st_mk_app_closed hk)
      (st_mk_let_closed := fun hk => ConLecheX86.F2.Compose.Closed.st_mk_let_closed hk)
      (st_mk_proj_closed := fun hk => ConLecheX86.F2.Compose.Closed.st_mk_proj_closed hk)
      (st_mk_bvar_closed := fun hk => ConLecheX86.F2.Compose.Closed.st_mk_bvar_closed hk)
      (walk_wrap_closed := fun hk => ConLecheX86.F2.Compose.Closed.walk_wrap_closed hk)
      (st_mk_fvar_closed := @fun _ code ro inst P =>
        @ConLecheX86.F2.Compose.Closed.st_mk_fvar_closed _ code ro inst P)
      (st_mk_sort_closed := @fun _ code ro inst P =>
        @ConLecheX86.F2.Compose.Closed.st_mk_sort_closed _ code ro inst P)
      (inst1C_plainM_of_callees := fun hM => ConLecheX86.F2.Compose.Bridge.L38.inst1C_plainM_of_callees hM)
      (instLPXK_of_native_dw := fun M => ConLecheX86.F2.Prove.F5c.Lift.CtyM.instLPXK_of_native_plain_dwM M)
      (famTele_c3M := H.fkc_famTele_c3M)
      (leafMkFVarIK_of_mkFVarCM := H.fkc_leafMkFVarIK_of_mkFVarCM)
      (PartC3_callees := H.w108)
      V EL hwh hinK hdqK nd (by lia)
  have hty : ConLecheX86.F2.Prove.F11.Nest.TierTypes (TM M V) :=
    ConLecheX86.F2.Prove.F11.Nest.tierTypes_of (ConLecheX86.F2.Compose.TierM.tierOfM_VR M V)
  have Lbv : ConLecheX86.F2.Prove.F5.HasLooseBVar.LbvView (TM M V).V := by
    rw [hV]
    exact ConLecheX86.F2.Compose.Bridge.Kept.lbvViewOf _
      (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL)
      (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptLbvM M V.WL)
  have hq : ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.QuotSlot (TM M V).V :=
    ConLecheX86.F2.Compose.Closed.NestShareM.quotSlot_tierOfM M V
      (fun h => ConLecheX86.F2.Compose.Supply.PartSlots.quotSlot_of_pins h)
  have hsb : (@ConLecheX86.F2.Prove.F11.G0.stripPisBodyC _ ConLecheX86.Model.RState (TM M V).I).Meets 0
      (Kraken.Labels.label! "ib_strip_pis_body") :=
    @ConLecheX86.F2.Compose.Closed.StripC3.ib_strip_pis_body_closed_c3 ro _ _ ConLecheX86.Model.RState
      (TM M V).I
  have hfr : (ConLecheX86.F2.Prove.F11.fvarRangeK (TM M V) 112).Meets 0 (Kraken.Labels.label! "ib_fvar_range") :=
    ConLecheX86.F2.Compose.Bridge.FvarTwo.fvarRangeK_of_door M V.WL (TM M V) hV (Nat.le_refl 112)
      (@ConLecheX86.F2.Compose.Bridge.FvarTwo.fvarDoor_of _ _ ConLecheX86.Model.RState (TM M V).I _ h_fr)
  have hno : (ConLecheX86.F2.Prove.F11.nestOccRK (TM M V) 96).Meets 0 (Kraken.Labels.label! "ib_nest_occ") :=
    H.nestOccRK M V.WL (TM M V) hV (Nat.le_refl 96)
      (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M V.WL)
      (ConLecheX86.F2.Compose.Closed.Part293.ib_nest_occ_closed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Lps_lps_has
        ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap h_no)
  have hft := H.famTele hM V.WL (TM M V) hV EL 112 (Nat.le_refl 112) hwh
  have hil : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK (TM M V) EL 32).Meets 0 (Kraken.Labels.label! "inst_lparams") :=
    ConLecheX86.F2.Prove.F5c.Lift.IlpX.instLPXK_of_lpsFit
      (ConLecheX86.F2.Prove.F5c.Lift.IlpXM.instLPXK_of_native_dw M V.WL (TM M V) hV EL (Nat.le_refl 32)
        (fun i0 => ConLecheX86.F2.Compose.Closed.PartC3.inst_lparams_c3 H.w108 (ro := ro) i0))
  have hip : (ConLecheX86.F2.Prove.F11.InstPis.ipwEC (TM M V) 32).Meets 0
      (Kraken.Labels.label! "ib_inst_pis_with") :=
    H.ipw M hM V (TM M V) hV 32 (by lia)
  have hoi : ∀ mode, (ConLecheX86.F2.Prove.F11.G4T.FSpec.outsideInstC (TM M V) mode 112 32 32).Meets 0
      (Kraken.Labels.label! "ib_target_outside_inst") := fun mode =>
    H.outsideInst (TM M V) mode 112 32 32 EL
      (ConLecheX86.F2.Compose.Bridge.FoundLiveW.foundLiveWithEnv _) (hft mode) hil hip
  have heq : (ConLecheX86.F2.Prove.Lvl.Equiv.equivK (TM M V).V ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "lvl_equiv") :=
    ConLecheX86.F2.Compose.Bridge.equivK_of_lvlEquivC
      (H.lvlEquiv M V.WL h_eqv h_simp h_leq h_succ h_max h_imax h_zero h_get h_put h_subst
        ConLecheX86.Prove.F7.fuelTop)
  have hle : (ConLecheX86.F2.Prove.F11.lvlEquivK (TM M V) 48).Meets 0 (Kraken.Labels.label! "lvl_equiv") :=
    ConLecheX86.F2.Compose.Bridge.lvlEquivK_of_equivK (TM M V) (Nat.le_refl 48) heq
  have hmo : (ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.majorOfC (TM M V) EL nd).Meets 0
      (Kraken.Labels.label! "ib_target_major_of") :=
    ConLecheX86.F2.Compose.Closed.ib_target_major_of_closed (ro := ro)
      (major_of_meets_final := H.mo_major_of_meets_final)
      (ib_nest_container_meets := fun hk T W hT L hty hef hal hsb hsl =>
        ConLecheX86.F2.Prove.F11.Nest.Proof.ib_nest_container_meets hk T W hT L hty hef hal hsb hsl)
      ConLecheX86.F2.Compose.Placed3.inf3l_F5_Spine_code_len
      ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_alloc
      ConLecheX86.F2.Compose.Placed3.inf3t_F11Nest2_ib_nest_container
      ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_has_loose_bvar
      ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_spine ConLecheX86.F2.Compose.Placed3.inf3t_G6a1_env_find
      (TM M V) (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
      (ConLecheX86.F2.Compose.TierM.tierOfM_VR M V) EL hty h_mo nd 0 48 112 32 32 112 96 Lbv
      (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)
      (Nat.le_trans (by decide) (by lia : 288 ≤ nd))
      hq hsb hfr hno hoi hle
  exact ConLecheX86.F2.Prove.F11.G4.P4.PinClose.ib_class_majors_meetsE (TM M V) EL hk nd
    hconst happ hmo hinf hfkc

theorem cbcX_c3M {ro : Program} (M : LMap) {Lb : Nat} (hM : M.Is Lb) (V : Views) [XHost]
    [HostOf ConLecheX86.Text.Version37.code ro] (H : Callees ro)
    (F : ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL) :
    ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (TM M V).V) (nd : Nat), 432 ≤ nd →
      (ConLecheX86.F2.Prove.F11.G4.P4.cbcXC (TM M V) L (nd + 96)).Meets 0
        (Kraken.Labels.label! "ib_check_block_classes") :=
  ConLecheX86.F2.Compose.Closed.CbcXMR.cbcX_ofMT (ro := ro) (V := V) M hM (H.cb_cbcX_ofM V)
    (H.cb_ib_class_read_tierM_of V) (mjEC_c3M (ro := ro) M hM V H F)

section Left

structure Left (ro : Program) : Prop where
  ipw : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) {Lb : Nat}, M.Is Lb → ∀ (V : Views) (T : ConLecheX86.F2.Prove.F11.TierI),
    T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL → ∀ (nd : Nat), 32 ≤ nd →
      (ConLecheX86.F2.Prove.F11.InstPis.ipwEC T nd).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with")
  lvlEquiv : ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    {k_eqv k_simp k_leq k_succ k_max k_imax k_zero k_get k_put k_subst : Nat},
    XInfixAt ConLecheX86.Text.Version37.fn.lvl_equiv k_eqv → XInfixAt ConLecheX86.Text.F2.fn.lvl_simplify k_simp →
    XInfixAt ConLecheX86.F2.Prove.Lvl.Leq.leqText k_leq → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lsucc k_succ →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lmax k_max → XInfixAt ConLecheX86.Text.Version37.fn.st_mk_limax k_imax →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lzero k_zero → XInfixAt ConLecheX86.Text.F2.fn.leqv_get k_get →
    XInfixAt ConLecheX86.Text.F2.fn.leqv_put k_put → XInfixAt ConLecheX86.Text.Version37.fn.lvl_subst_m k_subst →
    ∀ (n : Nat), (ConLecheX86.F2.Prove.F7.lvlEquivC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) n).Meets 0
      (Kraken.Labels.label! "lvl_equiv")
  replaceFVarsIC_wholeM : ∀ [XHost] (M : LMap) {L2 : ConLecheX86.Model.Lim2}
      (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ {dm nd : Nat},
      80 ≤ nd → 80 + dm ≤ ConLecheX86.Prove.F7.cStackSlack →
      (∀ (fe : ConLecheX86.Model.EnvV)
          (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
          (σ : ConLecheX86.Model.RState),
        ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
          ConLecheX86.Prove.Store.DeclWordOK2 σ.store x.img.us) →
      (∀ (vi0 : ConLecheX86.Prove.Store.StoreTImg) (st0 : ConLecheX86.Model.Store) (dd : Nat),
        ConLecheX86.F2.Compose.Bridge.RfvTwo.RfvDoor (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV vi0 st0) dm dd) →
      (ConLecheX86.F2.Prove.F11.G4.replaceFVarsIC T nd).Meets 0 (Kraken.Labels.label! "ib_replace_fvars")
  fvarRangeIC_wholeM : ∀ [XHost] (M : LMap) {L2 : ConLecheX86.Model.Lim2}
      (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ {nd : Nat}, 112 ≤ nd →
      @ConLecheX86.F2.Compose.Bridge.FvarTwo.FvarDoor _ ConLecheX86.Model.RState T.I →
      (ConLecheX86.F2.Prove.F11.G4.fvarRangeIC T nd).Meets 0 (Kraken.Labels.label! "ib_fvar_range")

theorem callees_of_left {ro : Program} (H : Left ro) : Callees ro where
  fkc_ib_family_key_checks_field := @ConLecheX86.F2.Compose.Supply.Part228.ib_family_key_checks_field
  fkc_found_types_of_withEnv := by
    intro _ W fe st img e h
    exact ConLecheX86.F2.Compose.Closed.Part137.found_types_of_withEnv W h
  fkc_famTele_c3M := by
    intro M V _ _
    exact ConLecheX86.F2.Compose.Closed.FamTeleMDis.famTele_c3M (ro := ro) M V
  fkc_leafMkFVarIK_of_mkFVarCM := fun inst M {L2} L T hV {entry} h nd =>
    @ConLecheX86.F2.Compose.Bridge.MakerKnot.PartRM.leafMkFVarIK_of_mkFVarCM inst M L2 L T hV entry h nd
  nestOccRK := @ConLecheX86.F2.Compose.Supply.PartM.nestOccRK_of_nestOccKM
  famTele := by
    intro _ _ M Lb hM L2 Lw
    exact ConLecheX86.F2.Compose.Closed.FamTeleMDis2.famTele_c3M_closed (ro := ro) hM Lw
  ipw := H.ipw
  outsideInst := ConLecheX86.F2.Compose.Closed.Part261b.ib_target_outside_inst_c3 (ro := ro)
  lvlEquiv := H.lvlEquiv
  mo_major_of_meets_final := by
    intro _ T L k hk
    exact ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.major_of_meets_final T L hk
  w108 := ConLecheX86.F2.Compose.Closed.C3Closed.part108Callees
    ⟨@ConLecheX86.F2.Compose.Supply.LvlSubstK.lvlSubstC_dw_wTg, @ConLecheX86.F2.Compose.Bridge.B11.mkLListVC_of_native⟩
  cb_cbcX_ofM := fun V M => ConLecheX86.F2.Compose.Closed.CbcXM.cbcX_ofM (ro := ro) (V := V) M
    H.replaceFVarsIC_wholeM H.fvarRangeIC_wholeM
  cb_ib_class_read_tierM_of := fun V => @ConLecheX86.F2.Compose.Closed.PartRead.PartRM.ib_class_read_tierM_of_closed ro V

/-- **`cbcX_c3M` relative to `Left`**: `cbcX_c3M` at `callees_of_left H`. -/
theorem cbcX_c3M_left {ro : Program} (M : LMap) {Lb : Nat} (hM : M.Is Lb) (V : Views) [XHost]
    [HostOf ConLecheX86.Text.Version37.code ro] (H : Left ro)
    (F : ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL) :
    ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink (TM M V).V) (nd : Nat), 432 ≤ nd →
      (ConLecheX86.F2.Prove.F11.G4.P4.cbcXC (TM M V) L (nd + 96)).Meets 0
        (Kraken.Labels.label! "ib_check_block_classes") :=
  cbcX_c3M (ro := ro) M hM V (callees_of_left H) F

end Left

end ConLecheX86.F2.Compose.Closed.MjECM
