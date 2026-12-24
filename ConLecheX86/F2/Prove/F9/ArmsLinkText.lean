import ConLecheX86.F2.Prove.F9.ArmsLink
import ConLecheX86.F2.Prove.F9.CheckConstantValText

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model.Arms

namespace ConLecheX86.F2.Prove.F9.Arms.Link

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Arms
variable [XHost] (A : ArmsIR)
variable {A}

/-- `check_constant_val` at the declaration level, from its outside callees. -/
theorem ccv_of {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.check_constant_val k) (hfv : AtDeclR A)
    (h : CcvOut A) : (ccvCR A).Meets 0 (Kraken.Labels.label! "check_constant_val") :=
  ConLecheX86.F2.Prove.F9.Arms.CheckConstantVal.ccv_meets_decl A (fvLift_of_atDeclR A hfv) hk h.find h.lit h.nodup h.hlb h.first h.names h.allLP h.resolve h.infer
    h.ensureSort

/-- The same with the answer of `names_pass` in its flags. -/
theorem ccv_ofK {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.check_constant_val k) (hfv : AtDeclR A)
    (h : CcvOut A) : (ccvCK A).Meets 0 (Kraken.Labels.label! "check_constant_val") :=
  ConLecheX86.F2.Prove.F9.Arms.CheckConstantVal.ccv_meets_declK A (fvLift_of_atDeclR A hfv) hk h.find h.lit h.nodup h.hlb h.first h.names h.allLP h.resolve h.infer
    h.ensureSort

/-- **`check_defn_val`** (kind tag 2) relative to its outside callees only. -/
theorem check_defn_val_linked {k k' : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.Arms.Code.declArms k)
    (hk' : XInfixAt ConLecheX86.Text.Version30.fn.check_constant_val k') (hfv : AtDeclR A)
    (hkd : KeepsDeclR A)
    (hN : (namesPassCR A).Meets 0 (Kraken.Labels.label! "names_pass")) (hc : CcvOut A) (hv : VcOut A)
    (hO : (F2.Prove.F9.PinsC.natOpXCR A).Meets 0 (Kraken.Labels.label! "nat_op_certify"))
    (hBy : (byteOpCR A A.K.byteOpArmH).Meets 0 (Kraken.Labels.label! "byte_op_certify"))
    (hD : (F2.Prove.F9.PinsC.divModXCR A).Meets 0 (Kraken.Labels.label! "div_mod_pin"))
    (hG : (ofListCR A).Meets 0 (Kraken.Labels.label! "of_list_gate"))
    (hI : (installCR A 2).Meets 0 (Kraken.Labels.label! "env_install_defn")) :
    (F2.Prove.F9.ArmX.armXCR A 2).Meets 0 (Kraken.Labels.label! "check_defn_val") :=
  ConLecheX86.F2.Prove.F9.Arms.DTO.check_defn_val_meets A hk hfv hkd hN (ccv_ofK hk' hfv hc) (vc_of hk hfv hv) hO hBy hD hG hI

/-- **`check_thm_val`** (kind tag 3) relative to its outside callees only. -/
theorem check_thm_val_linked {k k' : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.Arms.Code.declArms k)
    (hk' : XInfixAt ConLecheX86.Text.Version30.fn.check_constant_val k') (hfv : AtDeclR A)
    (hkd : KeepsDeclR A)
    (hN : (namesPassCR A).Meets 0 (Kraken.Labels.label! "names_pass")) (hc : CcvOut A) (hv : VcOut A) (hp : PcOut A)
    (hI : (installCR A 3).Meets 0 (Kraken.Labels.label! "env_install_thm")) :
    (armCR A 3).Meets 0 (Kraken.Labels.label! "check_thm_val") :=
  DTO.check_thm_val_meets_f2 A hk hfv hkd hN (ccv_ofK hk' hfv hc) (vc_of hk hfv hv) (pc_of hk hfv hp) hI

/-- **`check_opaque_val`** (kind tag 4) relative to its outside callees only. -/
theorem check_opaque_val_linked {k k' : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.Arms.Code.declArms k)
    (hk' : XInfixAt ConLecheX86.Text.Version30.fn.check_constant_val k') (hfv : AtDeclR A)
    (hkd : KeepsDeclR A)
    (hN : (namesPassCR A).Meets 0 (Kraken.Labels.label! "names_pass")) (hc : CcvOut A) (hv : VcOut A)
    (hR : (reducePinCR A).Meets 0 (Kraken.Labels.label! "reduce_pin"))
    (hI : (installCR A 4).Meets 0 (Kraken.Labels.label! "env_install_opaque")) :
    (armCR A 4).Meets 0 (Kraken.Labels.label! "check_opaque_val") :=
  ConLecheX86.F2.Prove.F9.Arms.DTO.check_opaque_val_meets A hk hfv hkd hN (ccv_ofK hk' hfv hc) (vc_of hk hfv hv) hR hI

/-- **`check_axiom`** (kind tag 1) relative to its outside callees only (`Quot.sound` goes to `quot_arm`). -/
theorem check_axiom_linked {k k' : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.Arms.Code.declArms k)
    (hk' : XInfixAt ConLecheX86.Text.Version30.fn.check_constant_val k') (hfv : AtDeclR A) (hkd : KeepsDeclR A)
    (hc : CcvOut A) (hq : QaOut A)
    (hS : (stdAxCR A).Meets 0 (Kraken.Labels.label! "std_axiom_ok"))
    (hT : (trustCR A).Meets 0 (Kraken.Labels.label! "trust_compiler_ok"))
    (hO : (ofRedCR A).Meets 0 (Kraken.Labels.label! "of_reduce_ax_ok"))
    (hIn : (installCR A 1).Meets 0 (Kraken.Labels.label! "env_install_axiom")) :
    (armCR A 1).Meets 0 (Kraken.Labels.label! "check_axiom") :=
  ConLecheX86.F2.Prove.F9.Arms.CheckAxiom.check_axiom_meets A hk hfv hkd (qa_of hk hfv hq) (ccv_of hk' hfv hc) hS hT hO hIn

end ConLecheX86.F2.Prove.F9.Arms.Link
