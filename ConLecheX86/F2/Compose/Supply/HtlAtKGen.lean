import ConLecheX86Text.Version26
import ConLecheX86.F2.Compose.Closed.GenRecMClose
import ConLecheX86.F2.Compose.Supply.G2LeafishM
import ConLecheX86.F2.Compose.Supply.PinsSrM
import ConLecheX86.F2.Prove.F11.DpinsECMeets
import ConLecheX86.F2.Compose.Bridge.MentAnyHM
import ConLecheX86.F2.Compose.Supply.F11Contracts
import ConLecheX86.F2.Compose.Closed.G4TPremsC3
import ConLecheX86.F2.Compose.Closed.Part293
import ConLecheX86.F2.Compose.Closed.ClassReadM
import ConLecheX86.F2.Prove.F11.DabsKnot152M
import ConLecheX86.F2.Compose.Closed.RfvDis
import ConLecheX86.F2.Compose.Closed.PiDomsC3M
import ConLecheX86.F2.Compose.Closed.GenRecMinorPay
import ConLecheX86.F2.Compose.Closed.OpenPisC3M
import ConLecheX86.F2.Compose.Closed.GenRecMotivePay
import ConLecheX86.F2.Compose.Closed.GenRecGrcPay
import ConLecheX86.F2.Compose.Supply.G4ClassesM
import ConLecheX86.F2.Compose.Supply.PartCrec
import ConLecheX86.F2.Compose.Closed.G3MotiveM
import ConLecheX86.F2.Compose.Closed.G3GrtM
import ConLecheX86.F2.Compose.Closed.G3MinorM
import ConLecheX86.F2.Compose.Closed.RulesOfM
import ConLecheX86.F2.Compose.Closed.F11Alloc
import ConLecheX86.F2.Prove.F11.G4.P0bProof
import ConLecheX86.F2.Prove.F11.G4.P7RuleCheckMeets
import ConLecheX86.F2.Compose.Closed.st_mk_llist
import ConLecheX86.F2.Compose.Closed.ib_gen_bindersDis
import ConLecheX86.F2.Compose.Closed.MentionsC3
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Compose.Supply.G4ClassesMDis
import ConLecheX86.F2.Compose.Bridge.LvlM
import ConLecheX86.F2.Compose.F5bCallees
import ConLecheX86.F2.Compose.Bridge.B11ChunkH2
import ConLecheX86.F2.Compose.Supply.LvlSubstKSupply
import ConLecheX86.F2.Compose.Closed.st_mk_lsucc
import ConLecheX86.F2.Compose.Closed.st_mk_lmax
import ConLecheX86.F2.Compose.Closed.st_mk_limax
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.F11.G4.P7RuleCheckMeetsText
import ConLecheX86.F2.Prove.F11.DabsKnot152MText

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.Closed.GenRecM

namespace ConLecheX86.F2.Compose.Supply.HtlAtKGen

theorem genRec_K
    (h_fieldsAgree : fieldsAgree_S) :
    ∀ [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version26.code ro]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (_hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views)
      (_F : ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL),
      ∀ nG : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 32 ≤ nG →
        (ConLecheX86.F2.Prove.F11.Dgen.genRecC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
          (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nG).Meets 0
          (Kraken.Labels.label! "ib_gen_rec_check") := by
  have h_grc : grc_S @ConLecheX86.F2.Prove.F11.G4.P7.mentionsAnyHIC @ConLecheX86.F2.Prove.F11.Pins.EC.pinsEC
      @ConLecheX86.F2.Prove.F11.G4.P7.rulesOfC := @ConLecheX86.F2.Compose.Closed.GenRecGrcPay.h_grc_paid
  have h_ipw : ipw_S := by
    intro _ ro _ M Lb hM V T hTV nd h16
    exact ConLecheX86.F2.Compose.Closed.G3M.ib_inst_pis_with_env_c3M (ro := ro) M hM V T hTV nd h16
  have h_feRC : feRC_S := by
    intro _ ro _ M V nd
    exact ConLecheX86.F2.Compose.Supply.G4ClassesM.feRC_tierOfM (ro := ro) M V nd
      ConLecheX86.F2.Compose.Supply.PartCrec.crecMake_meets_any
  have h_nfsEC : nfsEC_S := by
    intro _ ro _ M V n hn hfv hhlb hfr hrc habs hinf hdq
    exact ConLecheX86.F2.Compose.Supply.G4ClassesMDis.nfsEC_tierOfM (ro := ro) M V n hn
      hfv hhlb hfr hrc habs hinf hdq
  have h_formerTyC : formerTyC_S := by
    intro _ ro _ M V nB nF nI hnF hnI hwh hfvI hi1 hms har hpi
    exact ConLecheX86.F2.Compose.Supply.G4ClassesMDis.formerTyC_tierOfM (ro := ro) M V nB nF nI hnF hnI
      hwh hfvI hi1 hms har hpi
  have h_classesCtorsC : classesCtorsC_S := by
    intro _ ro _ M V nd hnd hop hno hfa hip
    exact ConLecheX86.F2.Compose.Supply.G4ClassesMDis.classesCtorsC_tierOfM (ro := ro) M V nd hnd
      hop hno hfa hip
  have h_pins : pins_S @ConLecheX86.F2.Prove.F11.Pins.EC.pinsEC := by
    intro _ ro _ M V nPi hnd
    exact ConLecheX86.F2.Compose.Supply.PinsSrM.pins_atM (ro := ro) ConLecheX86.F2.Prove.F11.Pins.EC.pinsEC
      (fun T {_k} hk nd hnd hres hlps hal hnn his hns hna =>
        ConLecheX86.F2.Prove.F11.Pins.EC.ib_target_pins_meets_env T hk nd hnd hres hlps hal hnn his hns hna)
      M V nPi hnd
  have h_envFindK : envFindK_S := by
    intro _ ro _ M V nc
    exact ConLecheX86.F2.Compose.Supply.G2M.envFindK_atM (ro := ro) M V nc
  have h_litShapeK : litShapeK_S := by
    intro _ ro _ M V hlsb nc hnc
    exact ConLecheX86.F2.Compose.Supply.G2M.litShapeK_atM (ro := ro) M V hlsb nc hnc
  have h_nameNodupIC : nameNodupIC_S := by
    intro _ ro _ M V nc hnc
    exact ConLecheX86.F2.Compose.Supply.G2M.nameNodupIC_atM (ro := ro) M V nc hnc
  have h_hasLooseBVarInK : hasLooseBVarInK_S := by
    intro _ ro _ M V KL nc
    exact ConLecheX86.F2.Compose.Supply.G2M.hasLooseBVarInK_atM (ro := ro) M V KL nc
  have h_allLPK : allLPK_S := by
    intro _ ro _ M V hlpb nc hnc
    exact ConLecheX86.F2.Compose.Supply.G2M.allLPK_atM (ro := ro) M V hlpb nc hnc
  have h_constsResolveK : constsResolveK_S := by
    intro _ ro _ M V hcrb nc hnc
    exact ConLecheX86.F2.Compose.Supply.G2M.constsResolveK_atM (ro := ro) M V hcrb nc hnc
  have h_mentionsAnyHIC : mentionsAnyHIC_S @ConLecheX86.F2.Prove.F11.G4.P7.mentionsAnyHIC := by
    intro _ ro _ M V hMHb nc hnc
    exact ConLecheX86.F2.Compose.Supply.G2M.mentionsAnyHIC_atM (ro := ro) M V hMHb nc hnc
  have h_ensureSortKC : ensureSortKC_S := by
    intro _ ro _ M V hwhnf nc hnc
    exact ConLecheX86.F2.Compose.Supply.G2M.ensureSortKC_atM (ro := ro) M V hwhnf nc hnc
  have h_mentAny : mentAny_S @ConLecheX86.F2.Prove.F11.G4.P7.mentionsAnyHIC := by
    intro _ L2 M L T hV nd hnd hwfit entry h
    exact ConLecheX86.F2.Compose.Bridge.MentAnyHM.mentionsAnyHIC_of_mentAnyCM M L T hV hnd hwfit h
  have h_lparam : lparam_S := by
    intro ro _ _
    exact ConLecheX86.F2.Compose.supply_st_mk_lparam_c3 (ro := ro)
  have h_nestOcc : nestOcc_S := by
    intro ro _ _
    exact ConLecheX86.F2.Compose.Closed.G4TPremsC3.nativeNestOcc_c3 (ro := ro)
      @ConLecheX86.F2.Compose.Closed.Part293.ib_nest_occ_closed
  have h_mkFVarIK : mkFVarIK_S := by
    intro _ M L2 L T hV entry h nd
    exact ConLecheX86.F2.Compose.Bridge.MakerKnot.PartRM.leafMkFVarIK_of_mkFVarCM M L T hV h nd
  have h_targetAbs : targetAbs_S := by
    intro _ _ M L2 L T hV k hk kap kla kpi kbv kle kpr kwr hap hla hpi hbv hle hpr hwr
    exact ConLecheX86.F2.Prove.F11.TargetAbs.Knot152M.targetAbsK_of_codeM M L T hV hk hap hla hpi hbv hle hpr hwr
  have h_rfv : rfv_S := by
    intro _ ro _ dm h32 hlt i0 st0 dd
    exact ConLecheX86.F2.Compose.Closed.RfvDis.ib_replace_fvars_closed_c3 (ro := ro) h32 hlt i0 st0 dd
  have h_piDoms : piDoms_S := by
    intro ro M Lb hM _ _ L2 L T hV nd dI h1 h2
    exact ConLecheX86.F2.Compose.Closed.PiDomsM.ib_target_pi_doms_with_closed_ec3M (ro := ro) M hM L T hV
      nd dI h1 h2
  have h_minor : minor_S := @ConLecheX86.F2.Compose.Closed.GenRecMinorPay.h_minor_paid
  have h_motive : motive_S := @ConLecheX86.F2.Compose.Closed.GenRecMotivePay.h_motive_paid
  have h_grtTy : grtTy_S := @ConLecheX86.F2.Compose.Closed.GenRecMotivePay.h_grtTy_paid
  have h_openPisEC_c3M : openPisEC_c3M_S := @ConLecheX86.F2.Compose.Closed.GenRecM.openPisEC_c3M
  have h_rulesOf : rulesOf_S @ConLecheX86.F2.Prove.F11.G4.P7.rulesOfC := by
    intro _ ro _ M Lb hM V F mode nd h96
    have D : ConLecheX86.F2.Compose.Closed.RulesOfM.Drivers :=
      ⟨fun f_alloc T {_k _k_al} mode nd hk h_al hP hG hR =>
          ConLecheX86.F2.Compose.Closed.F11Alloc.ib_class_rules_of_closed_of f_alloc T mode nd hk h_al hP hG hR,
       fun T {_k} hk nd hal hop hpd hsv hih han hct hap hbd har hlam =>
          ConLecheX86.F2.Prove.F11.G4.P0b.ib_class_gen_rule_meets T hk nd hal hop hpd hsv hih han hct hap hbd har
            hlam,
       fun T {_k} hk mode nd hH hA hC hI hS hM hMH =>
          ConLecheX86.F2.Prove.F11.G4.P7.RuleCheck.ib_class_rule_check_meets T hk mode nd hH hA hC hI hS hM hMH⟩
    obtain ⟨_, p_llist⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_llist
    obtain ⟨_, p_mkappn⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_mk_app_n
    obtain ⟨_, p_pieces⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_class_gen_pieces
    obtain ⟨_, p_pdw⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_target_pi_doms_with
    obtain ⟨_, p_al⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_alloc
    obtain ⟨_, p_app⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
    obtain ⟨_, p_bvar⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
    obtain ⟨_, p_lam⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
    obtain ⟨_, p_pi⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
    obtain ⟨_, p_let⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
    obtain ⟨_, p_proj⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
    obtain ⟨_, p_wrap⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
    obtain ⟨_, p_irm⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
    haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
    haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
    have C : ConLecheX86.F2.Compose.Closed.RulesOfM.Callees M V :=
      { mkLParam := ConLecheX86.F2.Compose.supply_st_mk_lparam_c3 (ro := ro)
        mkLList := ConLecheX86.F2.Compose.Closed.st_mk_llist_closed p_llist
        mkConst := ConLecheX86.F2.Compose.Closed.G3M.st_mk_const_c3R (ro := ro)
        openPis := fun T hV nd h96 =>
          ConLecheX86.F2.Compose.Closed.G3M.openPisIC_c3M (ro := ro) M V.WL T hV (by omega)
        piDoms := fun T hV nd h96 =>
          ConLecheX86.F2.Compose.Closed.G3M.ib_target_pi_doms_with_closed_ofM
            (fun h => ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 h) M hM V.WL T hV p_pdw nd 32 (by omega)
            (by omega) p_al p_app p_bvar p_lam p_pi p_let p_proj p_wrap p_irm
        ihParts := fun T hV nd h96 =>
          ConLecheX86.F2.Compose.Closed.G3M.ib_gen_ih_parts_c3M (ro := ro) M V.WL T hV nd (by omega)
        mkAppN := fun T hV nd h96 =>
          ConLecheX86.F2.Compose.F11Edges.G3M.mkAppNK_g4_atM M (V := V)
            (fun hk' hV' hdg' => ConLecheX86.F2.Compose.Closed.G3M.mk_app_n_c3R (ro := ro) hk' hV' hdg')
            T hV p_mkappn (by omega)
        mkApp := fun T hV _ _ =>
          ConLecheX86.F2.Compose.F11Edges.G3M.edge_ib_class_gen_rule__st_mk_appM M
            (fun h => ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 h) V.WL T hV p_app
        bind := fun T =>
          ConLecheX86.F2.Compose.Closed.ib_gen_bindersDis.ib_gen_binders_closed_c3 (ro := ro) T p_pieces
        mkLam := fun T hV _ _ =>
          ConLecheX86.F2.Compose.F11Edges.G3M.edge_ib_class_gen_rule__st_mk_lamM M
            (fun h => ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets h) V.WL T hV p_lam
        mentionsAnyH := fun T hV _ hnd =>
          ConLecheX86.F2.Compose.Bridge.MentAnyHM.mentionsAnyHIC_of_mentAnyCM M V.WL T hV hnd
            (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M V.WL)
            (ConLecheX86.F2.Compose.Closed.MentionsC3.ib_mentions_any_closed_c3 (ro := ro))
        slotVar := fun nd =>
          ConLecheX86.F2.Compose.Closed.G3M.ib_gen_slot_var_closed_c3M (ro := ro) M (V := V) nd }
    exact ConLecheX86.F2.Compose.Closed.RulesOfM.ib_class_rules_of_c3M (ro := ro) D M V C F mode nd h96
  intro _ ro _ M Lb hM V F nG hG
  exact @ConLecheX86.F2.Compose.Closed.GenRecMClose.gen_rec_check_atM_c @h_grc @h_pins
    @h_envFindK @h_litShapeK @h_nameNodupIC @h_hasLooseBVarInK @h_allLPK @h_constsResolveK
    @h_mentionsAnyHIC @h_ensureSortKC @h_mentAny
    @h_nfsEC @h_classesCtorsC @h_formerTyC @h_feRC @h_lparam
    @h_openPisEC_c3M @h_nestOcc @h_mkFVarIK @h_targetAbs @h_rfv
    @h_motive @h_minor @h_grtTy @h_ipw @h_fieldsAgree @h_piDoms @h_rulesOf _ ro _ M Lb hM V F nG hG

end ConLecheX86.F2.Compose.Supply.HtlAtKGen
