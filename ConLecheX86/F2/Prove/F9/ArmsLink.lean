import ConLecheX86.F2.Prove.F9.ArmsDTO
import ConLecheX86.F2.Prove.F9.ArmsDTOThm
import ConLecheX86.F2.Prove.F9.CheckConstantVal
import ConLecheX86.F2.Prove.F9.ValueCheck2
import ConLecheX86.F2.Prove.F9.PropCheck
import ConLecheX86.F2.Prove.F9.CheckAxiom
import ConLecheX86.F2.Prove.F9.QuotArm
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsCode2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.ArmsRead
import ConLecheX86.F2.Prove.F9.CcvTier
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmX193R
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.CcvTierR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model.Arms

namespace ConLecheX86.F2.Prove.F9.Arms.Link
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Arms

variable [XHost] (A : ArmsIR)

/-- `check_constant_val`'s ten outside callees. -/
structure CcvOut : Prop where
  find : (envFindCR A).Meets 0 (Kraken.Labels.label! "env_find")
  lit : (litShapeCR A).Meets 0 (Kraken.Labels.label! "lit_shape_ok")
  nodup : (lpsNodupCR A).Meets 0 (Kraken.Labels.label! "lps_nodup")
  hlb : (hlbCR A).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in")
  first : (namesFirstCR A).Meets 0 (Kraken.Labels.label! "names_first")
  names : (namesConstsCR A).Meets 0 (Kraken.Labels.label! "names_consts")
  allLP : (allLPCR A).Meets 0 (Kraken.Labels.label! "all_lparams_defined")
  resolve : (resolveCR A).Meets 0 (Kraken.Labels.label! "cv_resolve")
  infer : (inferCR A).Meets 0 (Kraken.Labels.label! "infer")
  ensureSort : (ensureSortCR A).Meets 0 (Kraken.Labels.label! "ensure_sort")

/-- `value_check`'s eight outside callees. -/
structure VcOut : Prop where
  first : (namesFirstCR A).Meets 0 (Kraken.Labels.label! "names_first")
  names : (namesConstsCR A).Meets 0 (Kraken.Labels.label! "names_consts")
  allLP : (allLPCR A).Meets 0 (Kraken.Labels.label! "all_lparams_defined")
  resolve : (resolveCR A).Meets 0 (Kraken.Labels.label! "cv_resolve")
  infer : (inferCR A).Meets 0 (Kraken.Labels.label! "infer")
  inferW : (inferWCR A).Meets 0 (Kraken.Labels.label! "infer_body")
  defeq : (defeqCR A).Meets 0 (Kraken.Labels.label! "defeq")
  hlb : (hlbCR A).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in")

/-- `prop_check`'s four outside callees. -/
structure PcOut : Prop where
  infer : (inferCR A).Meets 0 (Kraken.Labels.label! "infer")
  ensureSort : (ensureSortCR A).Meets 0 (Kraken.Labels.label! "ensure_sort")
  mkLZero : (mkLZeroCR A).Meets 0 (Kraken.Labels.label! "st_mk_lzero")
  lvlEquiv : (lvlEquivCR A).Meets 0 (Kraken.Labels.label! "lvl_equiv")

/-- `quot_arm`'s four outside callees. -/
structure QaOut : Prop where
  pin : (quotPinCR A).Meets 0 (Kraken.Labels.label! "quot_pin_hit")
  preds : (quotPredsCR A).Meets 0 (Kraken.Labels.label! "quot_preds_ok")
  form : (quotFormCR A).Meets 0 (Kraken.Labels.label! "quot_form_ok")
  install : (installQuotCR A).Meets 0 (Kraken.Labels.label! "env_install_quot")

variable {A}

/-- `value_check`, from its outside callees. -/
theorem vc_of {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.Arms.Code.declArms k) (hfv : AtDeclR A) (h : VcOut A) :
    (vcK A).Meets 0 (Kraken.Labels.label! "value_check") :=
  ValueCheck.value_check_meets_f2 A hk hfv h.first h.names h.allLP h.resolve h.infer h.inferW h.defeq h.hlb

/-- `prop_check`, from its outside callees. -/
theorem pc_of {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.Arms.Code.declArms k) (hfv : AtDeclR A) (h : PcOut A) :
    (pcCR A).Meets 0 (Kraken.Labels.label! "prop_check") :=
  PropCheck.prop_check_meets_f2 A hk hfv h.infer h.ensureSort h.mkLZero h.lvlEquiv

/-- `quot_arm`, from its outside callees. -/
theorem qa_of {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.Arms.Code.declArms k) (hfv : AtDeclR A) (h : QaOut A) :
    (qaCR A).Meets 0 (Kraken.Labels.label! "quot_arm") :=
  QuotArm.quot_arm_meets_f2 A hk hfv h.pin h.preds h.form h.install

/-- **`check_quot`** (kind tag 5) relative to its outside callees only. -/
theorem check_quot_linked {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.Arms.Code.declArms k) (hfv : AtDeclR A)
    (hq : QaOut A) : (armCR A 5).Meets 0 (Kraken.Labels.label! "check_quot") :=
  QuotArm.check_quot_meets_f2 A hk (qa_of hk hfv hq)

end ConLecheX86.F2.Prove.F9.Arms.Link
