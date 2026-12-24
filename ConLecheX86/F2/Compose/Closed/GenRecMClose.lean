import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Closed.GenRecM
import ConLecheX86.F2.Prove.F11.DpinsECCuts
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Compose.Supply.OvlPopM
import ConLecheX86.F2.Compose.Supply.PinsSrM
import ConLecheX86.F2.Compose.Supply.CcvEM
import ConLecheX86.F2.Compose.Closed.PartEF
import ConLecheX86.F2.Compose.Bridge.LeafAbsMapM
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Compose.Bridge.LeafAbsMapMText

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.F2.Compose.Closed.GenRecMClose

open X86WP X86WP.Mech X86WP.Heap SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Compose.Closed.GenRecM

theorem gen_rec_check_atM_c
    (h_grc : grc_S @ConLecheX86.F2.Prove.F11.G4.P7.mentionsAnyHIC @ConLecheX86.F2.Prove.F11.Pins.EC.pinsEC
      @ConLecheX86.F2.Prove.F11.G4.P7.rulesOfC)
    (h_pins : pins_S @ConLecheX86.F2.Prove.F11.Pins.EC.pinsEC)
    (h_envFindK : envFindK_S) (h_litShapeK : litShapeK_S) (h_nameNodupIC : nameNodupIC_S)
    (h_hasLooseBVarInK : hasLooseBVarInK_S) (h_allLPK : allLPK_S) (h_constsResolveK : constsResolveK_S)
    (h_mentionsAnyHIC : mentionsAnyHIC_S @ConLecheX86.F2.Prove.F11.G4.P7.mentionsAnyHIC)
    (h_ensureSortKC : ensureSortKC_S)
    (h_mentAny : mentAny_S @ConLecheX86.F2.Prove.F11.G4.P7.mentionsAnyHIC)
    (h_nfsEC : nfsEC_S) (h_classesCtorsC : classesCtorsC_S) (h_formerTyC : formerTyC_S) (h_feRC : feRC_S)
    (h_lparam : lparam_S)
    (h_openPisEC_c3M : openPisEC_c3M_S) (h_nestOcc : nestOcc_S)
    (h_mkFVarIK : mkFVarIK_S) (h_targetAbs : targetAbs_S) (h_rfv : rfv_S)
    (h_motive : motive_S) (h_minor : minor_S) (h_grtTy : grtTy_S) (h_ipw : ipw_S)
    (h_fieldsAgree : fieldsAgree_S) (h_piDoms : piDoms_S)
    (h_rulesOf : rulesOf_S @ConLecheX86.F2.Prove.F11.G4.P7.rulesOfC) :
    ∀ [XHost] {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (_hM : M.Is Lb) (V : ConLecheX86.F2.Compose.Views)
      (_F : ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL),
      ∀ nG : Nat, ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 32 ≤ nG →
        (ConLecheX86.F2.Prove.F11.Dgen.genRecC (ConLecheX86.F2.Compose.TierM.tierOfMR M V)
          (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nG).Meets 0
          (Kraken.Labels.label! "ib_gen_rec_check") :=
  @gen_rec_check_atM @ConLecheX86.F2.Prove.F11.Pins.EC.pinsEC @ConLecheX86.F2.Prove.F11.G4.P7.rulesOfC
    @ConLecheX86.F2.Prove.F11.G4.P7.mentionsAnyHIC @h_grc
    (by intros; apply ConLecheX86.F2.Compose.Supply.OvlPopM.ovlCellT_tierOfM <;> assumption)
    (by intros; apply ConLecheX86.F2.Compose.Supply.OvlPopM.popLookup_tierOfM <;> assumption)
    (by intros; apply ConLecheX86.F2.Compose.Supply.OvlPopM.ovlPopToN_meets_tierOfM <;> assumption)
    @h_pins
    (by intros; apply ConLecheX86.F2.Compose.Supply.PinsSrM.sr_atM <;> assumption)
    (by intros; apply ConLecheX86.F2.Compose.Supply.CcvEM.ccvEC_atM_s <;> assumption)
    @h_envFindK @h_litShapeK @h_nameNodupIC @h_hasLooseBVarInK @h_allLPK @h_constsResolveK
    @h_mentionsAnyHIC @h_ensureSortKC @h_mentAny
    @h_nfsEC @h_classesCtorsC @h_formerTyC @h_feRC
    (by intros; apply ConLecheX86.F2.Compose.Closed.PartEF.ib_large_elim_allowed_closed <;> assumption)
    @h_lparam
    (by intros; apply ConLecheX86.F2.Compose.Bridge.LeafAbsMapM.leafAbsRangeK_f5b1M <;> assumption)
    @h_openPisEC_c3M @h_nestOcc @h_mkFVarIK @h_targetAbs @h_rfv
    @h_motive @h_minor @h_grtTy @h_ipw @h_fieldsAgree @h_piDoms @h_rulesOf

end ConLecheX86.F2.Compose.Closed.GenRecMClose
