import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.Compose.ValueFamilyM
import ConLecheX86.Compose.Values.KeepsDeclCW
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Compose.Supply.PartArms
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Prove.F9.ArmsWholeStated
import ConLecheX86.F2.Compose.Placed3C16.Part1
import ConLecheX86.F2.Prove.F9.ArmsText
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Compose.ValueM (MapAt mapAtOf IM viewsAt)
open ConLecheX86.F2.Prove.F9.Arms (ArmsI ArmsIR AtDecl AtDeclR KeepsDecl KeepsDeclR)
open ConLecheX86.F2.Prove.F9.Arms.Link (CcvOut VcOut PcOut QaOut)

namespace ConLecheX86.F2.Compose.Supply.ArmsAtMap

/-- `decl_arms` (the blocks of the arms' proofs) is placed in the text's code. -/
theorem p_decl_arms : ConLecheX86.F2.Prove.F9.Arms.Code.declArms <:+: ConLecheX86.Text.Version14.code := by
  rw [ConLecheX86.F2.Prove.F9.Arms.Code.declArms_eq_text]
  exact ConLecheX86.F2.Compose.Placed3C16.inf3_decl_arms

theorem p_ccv : ConLecheX86.Text.F2.fn.check_constant_val <:+: ConLecheX86.Text.Version14.code :=
  ConLecheX86.F2.Compose.Placed3C16.inf3_check_constant_val

variable [XHost]

noncomputable abbrev armsAt (P : MapAt) (n : Nat) : ArmsIR :=
  ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole P.M (viewsAt P.M P.Lw P.is n).O (viewsAt P.M P.Lw P.is n).LR

/-- Its interface at the call's map and length IS the call's interface (by `rfl`). -/
theorem armsAt_toIface (a : CallArgs) : (armsAt (mapAtOf a) a.b.size).toIface = IM a := by
  rw [ConLecheX86.F2.Compose.ValueM.IM_eq]
  exact ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole_toIface _ _ _

/-- `AtDecl` at every map. -/
theorem atDecl_at (P : MapAt) (n : Nat) : AtDeclR (armsAt P n) :=
  ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole_atDecl _ _ _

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

theorem keepsDecl_at
    (keepsDecl_AW_closed : ∀ V : ConLecheX86.F2.Compose.Views,
      KeepsDeclR (ConLecheX86.F2.Prove.F9.Arms.Whole.armsWhole V.O V.LR))
    (P : MapAt) (n : Nat) : KeepsDeclR (armsAt P n) :=
  keepsDecl_congr
    (B := ConLecheX86.F2.Prove.F9.Arms.Whole.armsWhole (viewsAt P.M P.Lw P.is n).O (viewsAt P.M P.Lw P.is n).LR)
    rfl HEq.rfl (keepsDecl_AW_closed (viewsAt P.M P.Lw P.is n))

structure Callees (A : ArmsIR) : Prop where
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

theorem armsX_at_map
    (keepsDecl_AW_closed : ∀ V : ConLecheX86.F2.Compose.Views,
      KeepsDeclR (ConLecheX86.F2.Prove.F9.Arms.Whole.armsWhole V.O V.LR))
    (P : MapAt) (n : Nat) {ro : Program} [HostOf ConLecheX86.Text.Version14.code ro]
    (h : Callees (armsAt P n)) : ConLecheX86.Prove.F9.Decl.Kind.ArmsX (armsAt P n).toIface 0 :=
  ConLecheX86.F2.Compose.Supply.PartArms.arms_at_call (armsAt P n) (ro := ro)
    p_decl_arms p_ccv
    (atDecl_at P n) (keepsDecl_at keepsDecl_AW_closed P n) h.ccv h.vc h.pc h.qa h.natOp h.byteOp h.divMod h.ofList
    h.install1 h.install2 h.install3 h.install4 h.reducePin h.stdAx h.trust h.ofRed h.ind

theorem armsX_IM
    (keepsDecl_AW_closed : ∀ V : ConLecheX86.F2.Compose.Views,
      KeepsDeclR (ConLecheX86.F2.Prove.F9.Arms.Whole.armsWhole V.O V.LR))
    {ro : Program} [HostOf ConLecheX86.Text.Version14.code ro]
    (h : ∀ a : CallArgs, Callees (armsAt (mapAtOf a) a.b.size)) :
    ∀ a : CallArgs, ConLecheX86.Prove.F9.Decl.Kind.ArmsX (IM a) 0 :=
  fun a => armsX_at_map keepsDecl_AW_closed (mapAtOf a) a.b.size (ro := ro) (h a)

end ConLecheX86.F2.Compose.Supply.ArmsAtMap
