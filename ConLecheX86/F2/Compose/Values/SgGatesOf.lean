import ConLecheX86.Hand.F2.Prove.F9.CcvTierR
import ConLecheX86.F2.Prove.F9.PinsC.NatShape
import ConLecheX86.F2.Prove.F9.Sg.LiftTest
import ConLecheX86.F2.Prove.F9.Sg.LiftField
import ConLecheX86.F2.Prove.F9.Sg.GateSlots
import ConLecheX86.F2.Prove.F9.Sg.StrEnv
import ConLecheX86.F2.Prove.F9.Sg.StrCertPin
import ConLecheX86.F2.Prove.F9.Sg.OfListGate
import ConLecheX86.F2.Prove.F9.Sg.DeclGate
import ConLecheX86.F2.Prove.F9.PinsC.NatShapeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms (ArmsIR AtDeclR)
open ConLecheX86.F2.Prove.F9.PinsC
open ConLecheX86.F2.Prove.F9.Sg
open ConLecheX86.F2.Prove.Env.Tests (natLitEC strTableC byteArrC fieldC)
open ConLecheX86.Prove.F9.ArmX (kindXC gateXC)

namespace ConLecheX86.F2.Compose.Values.SgGatesOf

/-- **The environment's tests that the gates call**, over the cells that each reads. -/
structure GateTests [XHost] : Prop where
  natLit : natLitEC.Meets 0 (Kraken.Labels.label! "nat_lit_ok")
  strTable : strTableC.Meets 0 (Kraken.Labels.label! "str_table_ok")
  byteArr : byteArrC.Meets 0 (Kraken.Labels.label! "byte_arr_ok")
  field0 : fieldC.Meets 0 (Kraken.Labels.label! "field0_ok")

variable [XHost] {A : ArmsIR} {T : Tables2}

/-- **`sg_str_env`** at the arms view `A`. -/
theorem strEnv_of {kE kNS : Nat} (hkE : XInfixAt StrEnv.code kE)
    (hkNS : XInfixAt ConLecheX86.Text.F2.fn.nat_shape kNS) (hP : PinsCIR A T)
    (hL : ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin.CoreLaws A.C) (hAt : AtDeclR A) (hE : GateTests)
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) :
    (strEnvA A).Meets 0 (Kraken.Labels.label! "sg_str_env") :=
  StrEnv.sg_str_env_meets hkE hP hL (ConLecheX86.F2.Prove.F9.Arms.fvLift_of_atDeclR (A := A) hAt) gateSlots
    (byteArrA_of hP hE.byteArr)
    (natShapeA_of hP (ConLecheX86.F2.Prove.F9.PinsC.NatShape.nat_shape_meets_f2 T hkNS hEF)) (findA_of hP hEF) hEF

/-- **`str_cert_pin`** at the arms view `A`. -/
theorem strCertPin_of {k : Nat} (hk : XInfixAt StrPin.code k) (hP : PinsCIR A T)
    (hL : ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin.CoreLaws A.C) (hAt : AtDeclR A)
    (hSE : (strEnvA A).Meets 0 (Kraken.Labels.label! "sg_str_env"))
    (hLp : ∀ S, (loopA A S).Meets 0 (Kraken.Labels.label! "sg_loop")) :
    (strCertPinA A).Meets 0 (Kraken.Labels.label! "str_cert_pin") :=
  StrPin.str_cert_pin_meets hk hP hL (ConLecheX86.F2.Prove.F9.Arms.fvLift_of_atDeclR (A := A) hAt) gateSlots
    (litFlagsSpec hL) (by decide) fld_str hSE hLp

/-- **`of_list_gate`** at the arms view `A`. -/
theorem ofListGate_of {k kNS : Nat} (hk : XInfixAt OfList.code k)
    (hkNS : XInfixAt ConLecheX86.Text.F2.fn.nat_shape kNS) (hP : PinsCIR A T)
    (hL : ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin.CoreLaws A.C) (hAt : AtDeclR A)
    (hGE : ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin.GrowsExt A) (hE : GateTests)
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hS0 : (substA A).Meets 0 (Kraken.Labels.label! "subst_const0"))
    (hD : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq"))
    (hSE : (strEnvA A).Meets 0 (Kraken.Labels.label! "sg_str_env"))
    (hLp : ∀ S, (loopA A S).Meets 0 (Kraken.Labels.label! "sg_loop")) :
    (ofListGateA A).Meets 0 (Kraken.Labels.label! "of_list_gate") :=
  OfList.of_list_gate_meets hk hP hL (ConLecheX86.F2.Prove.F9.Arms.fvLift_of_atDeclR (A := A) hAt) hGE
    gateSlots (litFlagsSpec hL) (by decide) fld_ofList fld_char
    (natShapeA_of hP (ConLecheX86.F2.Prove.F9.PinsC.NatShape.nat_shape_meets_f2 T hkNS hEF))
    (field0A_of_eC hP hE.field0)
    (strTableA_of hP hE.strTable) (natLitA_of hP hE.natLit) (findA_of hP hEF) hSE hS0 hD hLp

/-- **`decl_gate`** at the interface of the arms view `A`. -/
theorem declGate_of {kS kG : Nat} (hkS : XInfixAt DeclStores.code kS) (hkG : XInfixAt DeclGate.code kG)
    (hP : PinsCIR A T) (hAt : AtDeclR A) (hGE : ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin.GrowsExt A)
    (hTop : TopKeep A) (hByte : LitByteLaw A) (hM : GateModel A) (hE : GateTests)
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hC : (strCertPinA A).Meets 0 (Kraken.Labels.label! "str_cert_pin"))
    (hK : (kindXC A.toIface none).Meets 0 (Kraken.Labels.label! "decl_kind")) :
    (gateXC A.toIface).Meets 0 (Kraken.Labels.label! "decl_gate") :=
  declGate_meets hkG hP hAt hGE hTop hByte hM (ConLecheX86.Prove.F9.Pin.gN_wk .stringName)
    (ConLecheX86.Prove.F9.Pin.gN_wk .stringOfByteArrayName) (declStoresString_meets hkS) hC hK
    (strTableA_of hP hE.strTable) (findA_of hP hEF)

end ConLecheX86.F2.Compose.Values.SgGatesOf
