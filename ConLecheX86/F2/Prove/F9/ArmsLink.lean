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

/-- `check_constant_val`'s eight outside callees. -/
structure CcvOut : Prop where
  find : (envFindCR A).Meets 0 (Kraken.Labels.label! "env_find")
  lit : (litShapeCR A).Meets 0 (Kraken.Labels.label! "lit_shape_ok")
  nodup : (lpsNodupCR A).Meets 0 (Kraken.Labels.label! "lps_nodup")
  hlb : (hlbCR A).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in")
  allLP : (allLPCR A).Meets 0 (Kraken.Labels.label! "all_lparams_defined")
  resolve : (resolveCR A).Meets 0 (Kraken.Labels.label! "cv_resolve")
  infer : (inferCR A).Meets 0 (Kraken.Labels.label! "infer")
  ensureSort : (ensureSortCR A).Meets 0 (Kraken.Labels.label! "ensure_sort")

/-- `value_check`'s six outside callees. -/
structure VcOut : Prop where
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

/-- `check_constant_val` at the declaration level, from its outside callees. -/
theorem ccv_of {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.check_constant_val k) (hfv : AtDeclR A)
    (h : CcvOut A) : (ccvCR A).Meets 0 (Kraken.Labels.label! "check_constant_val") :=
  ConLecheX86.F2.Prove.F9.Arms.CheckConstantVal.ccv_meets_decl A (fvLift_of_atDeclR A hfv) hk h.find h.lit h.nodup h.hlb h.allLP h.resolve h.infer
    h.ensureSort

/-- `value_check`, from its outside callees. -/
theorem vc_of {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.Arms.Code.declArms k) (hfv : AtDeclR A) (h : VcOut A) :
    (vcCR A).Meets 0 (Kraken.Labels.label! "value_check") :=
  ValueCheck.value_check_meets_f2 A hk hfv h.allLP h.resolve h.infer h.inferW h.defeq h.hlb

/-- `prop_check`, from its outside callees. -/
theorem pc_of {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.Arms.Code.declArms k) (hfv : AtDeclR A) (h : PcOut A) :
    (pcCR A).Meets 0 (Kraken.Labels.label! "prop_check") :=
  PropCheck.prop_check_meets_f2 A hk hfv h.infer h.ensureSort h.mkLZero h.lvlEquiv

/-- **`check_defn_val`** (kind tag 2) relative to its outside callees only. -/
theorem check_defn_val_linked {k k' : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.Arms.Code.declArms k)
    (hk' : XInfixAt ConLecheX86.Text.F2.fn.check_constant_val k') (hfv : AtDeclR A)
    (hkd : KeepsDeclR A)
    (hc : CcvOut A) (hv : VcOut A)
    (hO : (F2.Prove.F9.PinsC.natOpXCR A).Meets 0 (Kraken.Labels.label! "nat_op_certify"))
    (hBy : (byteOpCR A A.K.byteOpArmH).Meets 0 (Kraken.Labels.label! "byte_op_certify"))
    (hD : (F2.Prove.F9.PinsC.divModXCR A).Meets 0 (Kraken.Labels.label! "div_mod_pin"))
    (hG : (ofListCR A).Meets 0 (Kraken.Labels.label! "of_list_gate"))
    (hI : (installCR A 2).Meets 0 (Kraken.Labels.label! "env_install_defn")) :
    (F2.Prove.F9.ArmX.armXCR A 2).Meets 0 (Kraken.Labels.label! "check_defn_val") :=
  ConLecheX86.F2.Prove.F9.Arms.DTO.check_defn_val_meets A hk hfv hkd (ccv_of hk' hfv hc) (vc_of hk hfv hv) hO hBy hD hG hI

/-- **`check_thm_val`** (kind tag 3) relative to its outside callees only. -/
theorem check_thm_val_linked {k k' : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.Arms.Code.declArms k)
    (hk' : XInfixAt ConLecheX86.Text.F2.fn.check_constant_val k') (hfv : AtDeclR A)
    (hkd : KeepsDeclR A)
    (hc : CcvOut A) (hv : VcOut A) (hp : PcOut A)
    (hI : (installCR A 3).Meets 0 (Kraken.Labels.label! "env_install_thm")) :
    (armCR A 3).Meets 0 (Kraken.Labels.label! "check_thm_val") :=
  DTO.check_thm_val_meets_f2 A hk hfv hkd (ccv_of hk' hfv hc) (vc_of hk hfv hv) (pc_of hk hfv hp) hI

/-- **`check_opaque_val`** (kind tag 4) relative to its outside callees only. -/
theorem check_opaque_val_linked {k k' : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.Arms.Code.declArms k)
    (hk' : XInfixAt ConLecheX86.Text.F2.fn.check_constant_val k') (hfv : AtDeclR A)
    (hkd : KeepsDeclR A)
    (hc : CcvOut A) (hv : VcOut A)
    (hR : (reducePinCR A).Meets 0 (Kraken.Labels.label! "reduce_pin"))
    (hI : (installCR A 4).Meets 0 (Kraken.Labels.label! "env_install_opaque")) :
    (armCR A 4).Meets 0 (Kraken.Labels.label! "check_opaque_val") :=
  ConLecheX86.F2.Prove.F9.Arms.DTO.check_opaque_val_meets A hk hfv hkd (ccv_of hk' hfv hc) (vc_of hk hfv hv) hR hI

/-- `quot_arm`, from its outside callees. -/
theorem qa_of {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.Arms.Code.declArms k) (hfv : AtDeclR A) (h : QaOut A) :
    (qaCR A).Meets 0 (Kraken.Labels.label! "quot_arm") :=
  QuotArm.quot_arm_meets_f2 A hk hfv h.pin h.preds h.form h.install

/-- **`check_axiom`** (kind tag 1) relative to its outside callees only (`Quot.sound` goes to `quot_arm`). -/
theorem check_axiom_linked {k k' : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.Arms.Code.declArms k)
    (hk' : XInfixAt ConLecheX86.Text.F2.fn.check_constant_val k') (hfv : AtDeclR A) (hkd : KeepsDeclR A)
    (hc : CcvOut A) (hq : QaOut A)
    (hS : (stdAxCR A).Meets 0 (Kraken.Labels.label! "std_axiom_ok"))
    (hT : (trustCR A).Meets 0 (Kraken.Labels.label! "trust_compiler_ok"))
    (hO : (ofRedCR A).Meets 0 (Kraken.Labels.label! "of_reduce_ax_ok"))
    (hIn : (installCR A 1).Meets 0 (Kraken.Labels.label! "env_install_axiom")) :
    (armCR A 1).Meets 0 (Kraken.Labels.label! "check_axiom") :=
  ConLecheX86.F2.Prove.F9.Arms.CheckAxiom.check_axiom_meets A hk hfv hkd (qa_of hk hfv hq) (ccv_of hk' hfv hc) hS hT hO hIn

/-- **`check_quot`** (kind tag 5) relative to its outside callees only. -/
theorem check_quot_linked {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.Arms.Code.declArms k) (hfv : AtDeclR A)
    (hq : QaOut A) : (armCR A 5).Meets 0 (Kraken.Labels.label! "check_quot") :=
  QuotArm.check_quot_meets_f2 A hk (qa_of hk hfv hq)

end ConLecheX86.F2.Prove.F9.Arms.Link
