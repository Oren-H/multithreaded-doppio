import ConLecheX86Text.Version26
import ConLecheX86.Prove.F9.DeclKind
import ConLecheX86.Prove.F9.ArmsX141
import ConLecheX86.Prove.F9.ArmX193
import ConLecheX86.F2.Prove.F9.ArmsLink
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.ArmsWholeStated
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.F2.Prove.F9.ArmsLinkText

open Kraken.X64

namespace ConLecheX86.F2.Compose.Supply.PartArms

open X86WP
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Prove.F9.Arms (ArmsI ArmsIR AtDecl AtDeclR)
open ConLecheX86.F2.Prove.F9.Arms.Link (CcvOut VcOut PcOut QaOut)

variable [XHost] (A : ArmsIR)

/-- **The six arms as one record**, from the five linked theorems and the IND arm's own fact. -/
theorem arms_of_linked {k k' : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.F9.Arms.Code.declArms k)
    (hk' : XInfixAt ConLecheX86.Text.Version26.fn.check_constant_val k')
    (hfv : AtDeclR A) (hkd : ConLecheX86.F2.Prove.F9.Arms.KeepsDeclR A)
    (hN : (ConLecheX86.F2.Prove.F9.Arms.namesPassCR A).Meets 0 (Kraken.Labels.label! "names_pass"))
    (hc : CcvOut A) (hv : VcOut A) (hp : PcOut A) (hq : QaOut A)
    (hO : (ConLecheX86.F2.Prove.F9.PinsC.natOpXCR A).Meets 0 (Kraken.Labels.label! "nat_op_certify"))
    (hBy : (ConLecheX86.F2.Prove.F9.Arms.byteOpCR A A.K.byteOpArmH).Meets 0 (Kraken.Labels.label! "byte_op_certify"))
    (hD : (ConLecheX86.F2.Prove.F9.PinsC.divModXCR A).Meets 0 (Kraken.Labels.label! "div_mod_pin"))
    (hG : (ConLecheX86.F2.Prove.F9.Arms.ofListCR A).Meets 0 (Kraken.Labels.label! "of_list_gate"))
    (hI1 : (ConLecheX86.F2.Prove.F9.Arms.installCR A 1).Meets 0 (Kraken.Labels.label! "env_install_axiom"))
    (hI2 : (ConLecheX86.F2.Prove.F9.Arms.installCR A 2).Meets 0 (Kraken.Labels.label! "env_install_defn"))
    (hI3 : (ConLecheX86.F2.Prove.F9.Arms.installCR A 3).Meets 0 (Kraken.Labels.label! "env_install_thm"))
    (hI4 : (ConLecheX86.F2.Prove.F9.Arms.installCR A 4).Meets 0 (Kraken.Labels.label! "env_install_opaque"))
    (hR : (ConLecheX86.F2.Prove.F9.Arms.reducePinCR A).Meets 0 (Kraken.Labels.label! "reduce_pin"))
    (hS : (ConLecheX86.F2.Prove.F9.Arms.stdAxCR A).Meets 0 (Kraken.Labels.label! "std_axiom_ok"))
    (hT : (ConLecheX86.F2.Prove.F9.Arms.trustCR A).Meets 0 (Kraken.Labels.label! "trust_compiler_ok"))
    (hOr : (ConLecheX86.F2.Prove.F9.Arms.ofRedCR A).Meets 0 (Kraken.Labels.label! "of_reduce_ax_ok"))
    (hind : (ConLecheX86.Prove.F9.Decl.kindC A.toIface (some 6)).Meets 0
      (Kraken.Labels.label! "ib_check_ind_decl")) :
    ConLecheX86.Prove.F9.Decl.Kind.ArmsX A.toIface 0 where
  thm := ConLecheX86.Prove.F9.ArmX.withTbl_meets_of
    (ConLecheX86.F2.Prove.F9.Arms.Link.check_thm_val_linked (A := A) (hk := hk) (hk' := hk') (hfv := hfv)
      (hkd := hkd) (hN := hN) (hc := hc) (hv := hv) (hp := hp) (hI := hI3))
  defn := ConLecheX86.F2.Prove.F9.Arms.Link.check_defn_val_linked (A := A) (hk := hk) (hk' := hk') (hfv := hfv)
    (hkd := hkd) (hN := hN) (hc := hc) (hv := hv) (hO := hO) (hBy := hBy) (hD := hD) (hG := hG) (hI := hI2)
  ind := ConLecheX86.Prove.F9.ArmX.withTbl_meets_of hind
  ax := ConLecheX86.Prove.F9.ArmX.withTbl_meets_of
    (ConLecheX86.F2.Prove.F9.Arms.Link.check_axiom_linked (A := A) (hk := hk) (hk' := hk') (hfv := hfv)
      (hkd := hkd) (hc := hc) (hq := hq) (hS := hS) (hT := hT) (hO := hOr) (hIn := hI1))
  opq := ConLecheX86.Prove.F9.ArmX.withTbl_meets_of
    (ConLecheX86.F2.Prove.F9.Arms.Link.check_opaque_val_linked (A := A) (hk := hk) (hk' := hk') (hfv := hfv)
      (hkd := hkd) (hN := hN) (hc := hc) (hv := hv) (hR := hR) (hI := hI4))
  quot := ConLecheX86.Prove.F9.ArmX.withTbl_meets_of
    (ConLecheX86.F2.Prove.F9.Arms.Link.check_quot_linked (A := A) (hk := hk) (hfv := hfv) (hq := hq))

theorem arms_at_call {code ro : Program} [HostOf code ro]
    (hda : ConLecheX86.F2.Prove.F9.Arms.Code.declArms <:+: code)
    (hccv : ConLecheX86.Text.Version26.fn.check_constant_val <:+: code)
    (hfv : AtDeclR A) (hkd : ConLecheX86.F2.Prove.F9.Arms.KeepsDeclR A)
    (hN : (ConLecheX86.F2.Prove.F9.Arms.namesPassCR A).Meets 0 (Kraken.Labels.label! "names_pass"))
    (hc : CcvOut A) (hv : VcOut A) (hp : PcOut A) (hq : QaOut A)
    (hO : (ConLecheX86.F2.Prove.F9.PinsC.natOpXCR A).Meets 0 (Kraken.Labels.label! "nat_op_certify"))
    (hBy : (ConLecheX86.F2.Prove.F9.Arms.byteOpCR A A.K.byteOpArmH).Meets 0 (Kraken.Labels.label! "byte_op_certify"))
    (hD : (ConLecheX86.F2.Prove.F9.PinsC.divModXCR A).Meets 0 (Kraken.Labels.label! "div_mod_pin"))
    (hG : (ConLecheX86.F2.Prove.F9.Arms.ofListCR A).Meets 0 (Kraken.Labels.label! "of_list_gate"))
    (hI1 : (ConLecheX86.F2.Prove.F9.Arms.installCR A 1).Meets 0 (Kraken.Labels.label! "env_install_axiom"))
    (hI2 : (ConLecheX86.F2.Prove.F9.Arms.installCR A 2).Meets 0 (Kraken.Labels.label! "env_install_defn"))
    (hI3 : (ConLecheX86.F2.Prove.F9.Arms.installCR A 3).Meets 0 (Kraken.Labels.label! "env_install_thm"))
    (hI4 : (ConLecheX86.F2.Prove.F9.Arms.installCR A 4).Meets 0 (Kraken.Labels.label! "env_install_opaque"))
    (hR : (ConLecheX86.F2.Prove.F9.Arms.reducePinCR A).Meets 0 (Kraken.Labels.label! "reduce_pin"))
    (hS : (ConLecheX86.F2.Prove.F9.Arms.stdAxCR A).Meets 0 (Kraken.Labels.label! "std_axiom_ok"))
    (hT : (ConLecheX86.F2.Prove.F9.Arms.trustCR A).Meets 0 (Kraken.Labels.label! "trust_compiler_ok"))
    (hOr : (ConLecheX86.F2.Prove.F9.Arms.ofRedCR A).Meets 0 (Kraken.Labels.label! "of_reduce_ax_ok"))
    (hind : (ConLecheX86.Prove.F9.Decl.kindC A.toIface (some 6)).Meets 0
      (Kraken.Labels.label! "ib_check_ind_decl")) :
    ConLecheX86.Prove.F9.Decl.Kind.ArmsX A.toIface 0 := by
  obtain ⟨k, hk⟩ := HostOf.placed (ro := ro) hda
  obtain ⟨k', hk'⟩ := HostOf.placed (ro := ro) hccv
  exact arms_of_linked A hk hk' hfv hkd hN hc hv hp hq hO hBy hD hG hI1 hI2 hI3 hI4 hR hS hT hOr hind

end ConLecheX86.F2.Compose.Supply.PartArms
