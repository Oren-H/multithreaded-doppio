import ConLecheX86.Compose.ValueFamilyM
import ConLecheX86.Compose.Values.KeepsDeclCW
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Prove.F9.ArmsWholeStated
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Prove.F9.ArmsX141
import ConLecheX86.F2.Prove.F9.ArmsLink
import ConLecheX86.Compose.Placed3.Base

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Compose.ValueM (MapAt mapAtOf)
open ConLecheX86.F2.Prove.F9.Arms (ArmsI ArmsIR AtDecl AtDeclR KeepsDeclR)
open ConLecheX86.F2.Prove.F9.Arms.Link (CcvOut VcOut PcOut QaOut)

namespace ConLecheX86.F2.Compose.Supply.ArmsAtMap

variable [XHost]

/-- **`KeepsDecl` reads only the model `C` and the kernel `K`**: two arms tables with the same two are the same
proposition. -/
theorem keepsDecl_congr {A B : ArmsIR} (hC : A.C = B.C) (hK : HEq A.K B.K) (h : KeepsDeclR B) :
    KeepsDeclR A := by
  cases A
  cases B
  dsimp only at hC hK
  subst hC
  cases hK
  exact h

structure Callees (A : ArmsIR) : Prop where
  pass : (ConLecheX86.F2.Prove.F9.Arms.namesPassCR A).Meets 0 (Kraken.Labels.label! "names_pass")
  ccv : CcvOut A
  vc : VcOut A
  pc : PcOut A
  qa : QaOut A
  natOp : (ConLecheX86.F2.Prove.F9.PinsC.natOpXCR A).Meets 0 (Kraken.Labels.label! "nat_op_certify")
  byteOp : (ConLecheX86.F2.Prove.F9.Arms.byteOpCR A A.K.byteOpArmH).Meets 0 (Kraken.Labels.label! "byte_op_certify")
  divMod : (ConLecheX86.F2.Prove.F9.PinsC.divModXCR A).Meets 0 (Kraken.Labels.label! "div_mod_pin")
  ofList : (ConLecheX86.F2.Prove.F9.Arms.ofListCR A).Meets 0 (Kraken.Labels.label! "of_list_gate")
  install1 : (ConLecheX86.F2.Prove.F9.Arms.installCR A 1).Meets 0 (Kraken.Labels.label! "env_install_axiom")
  install2 : (ConLecheX86.F2.Prove.F9.Arms.installCR A 2).Meets 0 (Kraken.Labels.label! "env_install_defn")
  install3 : (ConLecheX86.F2.Prove.F9.Arms.installCR A 3).Meets 0 (Kraken.Labels.label! "env_install_thm")
  install4 : (ConLecheX86.F2.Prove.F9.Arms.installCR A 4).Meets 0 (Kraken.Labels.label! "env_install_opaque")
  reducePin : (ConLecheX86.F2.Prove.F9.Arms.reducePinCR A).Meets 0 (Kraken.Labels.label! "reduce_pin")
  stdAx : (ConLecheX86.F2.Prove.F9.Arms.stdAxCR A).Meets 0 (Kraken.Labels.label! "std_axiom_ok")
  trust : (ConLecheX86.F2.Prove.F9.Arms.trustCR A).Meets 0 (Kraken.Labels.label! "trust_compiler_ok")
  ofRed : (ConLecheX86.F2.Prove.F9.Arms.ofRedCR A).Meets 0 (Kraken.Labels.label! "of_reduce_ax_ok")
  ind : (ConLecheX86.Prove.F9.Decl.kindC A.toIface (some 6)).Meets 0 (Kraken.Labels.label! "ib_check_ind_decl")

end ConLecheX86.F2.Compose.Supply.ArmsAtMap
