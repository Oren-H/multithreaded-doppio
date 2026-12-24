import ConLecheX86.F2.Compose.Supply.CrDoorAt
import ConLecheX86.F2.Compose.Supply.BlockWalksText
import ConLecheX86.F2.Compose.Supply.ZeroWordsText
import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.F11.View
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Bridge.KnotTieM
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Bridge.MakerLeafM
import ConLecheX86.F2.Compose.Bridge.LeafMakersAM
import ConLecheX86.F2.Compose.Bridge.PartMakerLeafM
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Compose.Closed.AllLpM
import ConLecheX86.F2.Compose.Bridge.B14
import ConLecheX86.F2.Compose.Bridge.B15
import ConLecheX86.F2.Prove.F9.F9ResolveM
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Compose.Supply.PartRulesOf
import ConLecheX86.F2.Compose.Supply.EdgesAt33
import ConLecheX86.F2.Compose.Bridge.LbvViewOf
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.F2.Compose.Bridge.KeptLbvM
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsRO
import ConLecheX86.F2.Compose.Supply.PartF11
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Compose.Bridge.MentAnyIM
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Compose.Bridge.LeafAbsMapM
import ConLecheX86.Hand.Compose.PlacedLpu
import ConLecheX86.Hand.Compose.PlacedLpu2
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Compose.TierF11R
import ConLecheX86.F2.Compose.Supply.LitFlagsAt
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsROText
import ConLecheX86.F2.Compose.Bridge.LeafAbsMapMText
import ConLecheX86.F2.Prove.F9.CrBin
import ConLecheX86.F2.Prove.F9.CrBridge
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Compose.NamesFirstClosed

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost XInfixAt)
open ConLecheX86.Model (Lim2)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.RulesOfM

variable [XHost]

structure Drivers : Prop where
  /-- record `ConLecheX86.Compose.Closed.F11Alloc.ib_class_rules_of_closed_of` -/
  ib_class_rules_of_closed_of :
    (∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) →
    ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k k_al : Nat} (mode : ConLeche.CheckMode) (nd : Nat),
    XInfixAt ConLecheX86.Text.F2.fn.ib_class_rules_ok k →
    XInfixAt ConLecheX86.Text.F2.fn.ib_alloc k_al →
    (ConLecheX86.F2.Prove.F11.G4.paramLevelsIC T nd).Meets 0 (Kraken.Labels.label! "ib_param_levels") →
    (ConLecheX86.F2.Prove.F11.G4.P0b.genRuleC T nd).Meets 0 (Kraken.Labels.label! "ib_class_gen_rule") →
    (ConLecheX86.F2.Prove.F11.G4.P7.rcC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rule_check") →
    (ConLecheX86.F2.Prove.F11.G4.P7.rulesOfC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rules_of")
  /-- record `ConLecheX86.Prove.F11.G4.P0b.ib_class_gen_rule_meets` -/
  ib_class_gen_rule_meets : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_rule k → ∀ (nd : Nat),
    ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
    (ConLecheX86.F2.Prove.F11.openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis") →
    (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsC T nd).Meets 0
      (Kraken.Labels.label! "ib_target_pi_doms_with") →
    (ConLecheX86.F2.Prove.F11.G4.P1.slotVarC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_slot_var") →
    (ConLecheX86.F2.Prove.F11.G4.P2.ihPartsIC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_ih_parts") →
    (ConLecheX86.F2.Prove.F11.G4.mkAppNK T nd).Meets 0 (Kraken.Labels.label! "mk_app_n") →
    (ConLecheX86.F2.Prove.F11.mkConstK T nd).Meets 0 (Kraken.Labels.label! "st_mk_const") →
    (ConLecheX86.F2.Prove.F7.mkAppK T.V nd).Meets 0 (Kraken.Labels.label! "st_mk_app") →
    (ConLecheX86.F2.Prove.F11.G4.P1.bindC T).Meets 0 (Kraken.Labels.label! "ib_gen_binders") →
    (ConLecheX86.F2.Prove.F11.G4.absRangeK T nd).Meets 0 (Kraken.Labels.label! "abs_range") →
    (ConLecheX86.F2.Prove.F7.mkLamK T.V nd).Meets 0 (Kraken.Labels.label! "st_mk_lam") →
    (ConLecheX86.F2.Prove.F11.G4.P0b.genRuleC T nd).Meets 0 (Kraken.Labels.label! "ib_class_gen_rule")
  /-- record `ConLecheX86.Prove.F11.G4.P7.RuleCheck.ib_class_rule_check_meets` -/
  ib_class_rule_check_meets : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.ib_class_rules_ok k → ∀ (mode : ConLeche.CheckMode) (nd : Nat),
    (ConLecheX86.F2.Prove.F11.hasLooseBVarInK T nd).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in") →
    (ConLecheX86.F2.Prove.F11.allLPK T nd).Meets 0 (Kraken.Labels.label! "all_lparams_defined") →
    (ConLecheX86.F2.Prove.F11.constsResolveK T nd).Meets 0 (Kraken.Labels.label! "consts_resolve") →
    (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "infer") →
    (ConLecheX86.F2.Prove.F11.G4.stripLamsIC T nd).Meets 0 (Kraken.Labels.label! "ib_strip_lams") →
    (ConLecheX86.F2.Prove.F11.G4.mentionsAnyIC T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any") →
    (ConLecheX86.F2.Prove.F11.G4.P7.mentionsAnyHIC T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any") →
    (ConLecheX86.F2.Prove.F11.G4.P7.rcC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rule_check")

structure Callees (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) : Prop where
  /-- record `MkLParam.st_mk_lparam_meets` over `Closed.st_gen_fix_closed` (the native contract) -/
  mkLParam : ConLecheX86.F2.Prove.Store.MkLParam.mkLParamC.Meets 0 (Kraken.Labels.label! "st_mk_lparam")
  mkLList : ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 (Kraken.Labels.label! "st_mk_llist")
  mkConst : ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets 0 (Kraken.Labels.label! "st_mk_const")
  openPis : ∀ (T : ConLecheX86.F2.Prove.F11.TierI),
    T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL → ∀ nd, 96 ≤ nd →
    (ConLecheX86.F2.Prove.F11.openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis")
  piDoms : ∀ (T : ConLecheX86.F2.Prove.F11.TierI),
    T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL → ∀ nd, 96 ≤ nd →
    (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsC T nd).Meets 0 (Kraken.Labels.label! "ib_target_pi_doms_with")
  ihParts : ∀ (T : ConLecheX86.F2.Prove.F11.TierI),
    T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL → ∀ nd, 96 ≤ nd →
    (ConLecheX86.F2.Prove.F11.G4.P2.ihPartsIC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_ih_parts")
  mkAppN : ∀ (T : ConLecheX86.F2.Prove.F11.TierI),
    T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL → ∀ nd, 96 ≤ nd →
    (ConLecheX86.F2.Prove.F11.G4.mkAppNK T nd).Meets 0 (Kraken.Labels.label! "mk_app_n")
  mkApp : ∀ (T : ConLecheX86.F2.Prove.F11.TierI),
    T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL → ∀ nd, 96 ≤ nd →
    (ConLecheX86.F2.Prove.F7.mkAppK T.V nd).Meets 0 (Kraken.Labels.label! "st_mk_app")
  /-- record `Closed.ib_gen_binders_closed` -/
  bind : ∀ (T : ConLecheX86.F2.Prove.F11.TierI),
    (ConLecheX86.F2.Prove.F11.G4.P1.bindC T).Meets 0 (Kraken.Labels.label! "ib_gen_binders")
  mkLam : ∀ (T : ConLecheX86.F2.Prove.F11.TierI),
    T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL → ∀ nd, 96 ≤ nd →
    (ConLecheX86.F2.Prove.F7.mkLamK T.V nd).Meets 0 (Kraken.Labels.label! "st_mk_lam")
  mentionsAnyH : ∀ (T : ConLecheX86.F2.Prove.F11.TierI),
    T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL → ∀ nd, 80 ≤ nd →
    (ConLecheX86.F2.Prove.F11.G4.P7.mentionsAnyHIC T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any")
  slotVar : ∀ nd, (ConLecheX86.F2.Prove.F11.G4.P1.slotVarC
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V) nd).Meets 0 (Kraken.Labels.label! "ib_gen_slot_var")

section C3

variable {ro : Program} [hro : HostOf ConLecheX86.Text.Version37.code ro]
include hro

theorem paramLevelsIC_c3M (D : Drivers) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (V : ConLecheX86.F2.Compose.Views) (C : Callees M V) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (nd : Nat) (hnd : 24 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.G4.paramLevelsIC T nd).Meets 0 (Kraken.Labels.label! "ib_param_levels") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11Leaf1_ib_param_levels
  exact ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsRO.ib_param_levels_meetsIC T hk 0 nd hnd (by decide)
    (ConLecheX86.F2.Compose.Bridge.MakerLeafM.leafMkLParamKM_of_mkLParamC M V.WL T hV C.mkLParam 0)
    (ConLecheX86.F2.Compose.Bridge.LeafMakersAM.leafMkLListKM_of_mkLListC M V.WL T hV C.mkLList 0)

theorem gen_rule_coreM (D : Drivers) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (V : ConLecheX86.F2.Compose.Views) (C : Callees M V) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_rule k) (nd : Nat) (hnd : 112 ≤ nd)
    (hsv : (ConLecheX86.F2.Prove.F11.G4.P1.slotVarC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_slot_var")) :
    (ConLecheX86.F2.Prove.F11.G4.P0b.genRuleC T nd).Meets 0 (Kraken.Labels.label! "ib_class_gen_rule") := by
  have h96 : 96 ≤ nd := by omega
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨_, p_alloc⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_alloc
  obtain ⟨_, p_ar⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_abs_range
  obtain ⟨_, p_app⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
  obtain ⟨_, p_lam⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_lam
  obtain ⟨_, p_pi⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_pi
  obtain ⟨_, p_bvar⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_bvar
  obtain ⟨_, p_let⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_let
  obtain ⟨_, p_proj⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj
  obtain ⟨_, p_wrap⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  exact D.ib_class_gen_rule_meets T hk nd (ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 p_alloc)
    (C.openPis T hV nd h96) (C.piDoms T hV nd h96) hsv (C.ihParts T hV nd h96) (C.mkAppN T hV nd h96)
    (ConLecheX86.F2.Compose.Bridge.MakerKnot.MLM.mkConstK_wholeM M V.WL T hV C.mkConst nd)
    (C.mkApp T hV nd h96) (C.bind T)
    (ConLecheX86.F2.Compose.Bridge.LeafAbsMapM.g4AbsRangeK_checker2M M V.WL T hV p_ar nd (by omega)
      p_app p_lam p_pi p_bvar p_let p_proj p_wrap)
    (C.mkLam T hV nd h96)

theorem rule_check_c3M (D : Drivers) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (V : ConLecheX86.F2.Compose.Views) (C : Callees M V) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
    (mode : ConLeche.CheckMode) (nd : Nat) (hnd : 96 ≤ nd)
    (hI : (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "infer")) :
    (ConLecheX86.F2.Prove.F11.G4.P7.rcC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rule_check") := by
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11Gen1_ib_class_rules_ok
  obtain ⟨_, hkw⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  obtain ⟨_, hkal⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_G9c1_all_lparams_defined
  obtain ⟨_, hkcr⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_G9c1_consts_resolve
  obtain ⟨_, hkef⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_G6a1_env_find
  obtain ⟨_, hkm⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11Walk1_ib_mentions_any
  obtain ⟨_, hkl⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Lps_lps_has
  have hw := ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn hkw
  have hma := ConLecheX86.F2.Compose.Supply.PartF11.mentions_any_field hkm
    (ConLecheX86.F2.Prove.F9.LpsHas.lps_has_meets_f2 hkl) hw
  obtain ⟨_, hksp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_strip_pis
  have Lb : ConLecheX86.F2.Prove.F5.HasLooseBVar.LbvView T.V :=
    hV ▸ ConLecheX86.F2.Compose.Bridge.Kept.lbvViewOf _
      (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL)
      (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptLbvM M V.WL)
  exact D.ib_class_rule_check_meets T hk mode nd
    (ConLecheX86.F2.Compose.Supply.PartRulesOf.hasLooseBVarInK_placed (ro := ro)
      ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_has_loose_bvar T nd Lb)
    (ConLecheX86.F2.Compose.Bridge.B14.allLPK_of_allLPDN
      (ConLecheX86.F2.Compose.Closed.OfM.all_lparams_defined_closedM (ro := ro)
        ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap ConLecheX86.Hand.Compose.PlacedLpu.inf3_lpu ConLecheX86.Hand.Compose.PlacedLpu2.inf3_lpu2 T M nd hnd V.WL hV
        hkal (ConLecheX86.Hand.Compose.NamesFirstClosed.names_first_at (ro := ro))))
    (ConLecheX86.F2.Compose.Bridge.B15.constsResolveK_of_constsResolveDC
      ((ConLecheX86.F2.Compose.Supply.crDoor_at ro).knot M V.WL T hV (by omega))
      (Nat.le_refl nd))
    hI (ConLecheX86.F2.Compose.Supply.EdgesAt33.stripLamsIC_meets (T := T) nd hksp) 
    (ConLecheX86.F2.Compose.Bridge.MentAnyTwo.mentionsAnyIC_of_door M V.WL T hV (by omega)
      (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M V.WL) hma) (C.mentionsAnyH T hV nd (by omega))

theorem ib_class_rules_of_c3vM (D : Drivers) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (V : ConLecheX86.F2.Compose.Views) (C : Callees M V) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)
    (mode : ConLeche.CheckMode) (nd : Nat) (hnd : 112 ≤ nd)
    (hsv : (ConLecheX86.F2.Prove.F11.G4.P1.slotVarC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_slot_var"))
    (hI : (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Prove.F7.fuelTop).Meets 0
      (Kraken.Labels.label! "infer")) :
    (ConLecheX86.F2.Prove.F11.G4.P7.rulesOfC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rules_of") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11Gen1_ib_class_rules_ok
  obtain ⟨_, h_al⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_alloc
  obtain ⟨_, hkg⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11Gen1_ib_class_gen_rule
  exact D.ib_class_rules_of_closed_of (fun h => ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 h) T mode nd hk h_al
    (paramLevelsIC_c3M (ro := ro) D M V C T hV nd (by omega))
    (gen_rule_coreM (ro := ro) D M V C T hV hkg nd hnd hsv)
    (rule_check_c3M (ro := ro) D M V C T hV mode nd (by omega) hI)

theorem ib_class_rules_of_c3M (D : Drivers) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (V : ConLecheX86.F2.Compose.Views) (C : Callees M V)
    (F : ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL) (mode : ConLeche.CheckMode) (nd : Nat) (hnd : 112 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.G4.P7.rulesOfC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) mode nd).Meets 0
      (Kraken.Labels.label! "ib_class_rules_of") :=
  ib_class_rules_of_c3vM (ro := ro) D M V C (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
    (ConLecheX86.F2.Compose.TierM.theTierM_V_wholeR M V.WL) mode nd hnd (C.slotVar nd)
    (ConLecheX86.F2.Compose.KnotM.infer_at_fuelTop M V.WL F)

end C3

end ConLecheX86.F2.Compose.Closed.RulesOfM
