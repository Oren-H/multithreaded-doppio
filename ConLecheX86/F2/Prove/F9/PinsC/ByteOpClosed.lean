import ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify
import ConLecheX86.F2.Prove.F9.PinsC.ByteOpFacts

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms

namespace ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify

/-- **`byte_op_certify` meets `byteOpCR A A.K.byteOpArmH`** at every placement of its blocks. -/
theorem byteOpCertify_meets [XHost] (A : ArmsIR) {k : Nat} (T : Tables2) (hk : XInfixAt code k)
    (hK : ∀ wk V ci, A.K.byteOpArmH wk V ci = ByteOps.byteOpArmHF2 A.C V ci ci.cv.name)
    (hP : PinsCIR A T) (hL : ConLecheX86.Prove.F9.PinsC.NatOpCertify.CoreLaws A.C) (hFL : NatOpCertify.FvLiftQ A)
    (hBA : (byteArrC T).Meets 0 (Kraken.Labels.label! "byte_arr_ok"))
    (hNL : (natLitC T).Meets 0 (Kraken.Labels.label! "nat_lit_ok"))
    (hLN : (litNameC T).Meets 0 (Kraken.Labels.label! "lit_name_ok"))
    (hTW : (byteTowerC T).Meets 0 (Kraken.Labels.label! "byte_tower_ok"))
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hS : (substConst0C T).Meets 0 (Kraken.Labels.label! "subst_const0"))
    (hD : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq")) :
    (byteOpCR A A.K.byteOpArmH).Meets 0 (Kraken.Labels.label! "byte_op_certify") :=
  byteOpCertify_meets_code A A.K.byteOpArmH T hk hK hP byteFacts hL hFL litNameOk_uint8 hBA hNL hLN hTW hEF hS hD

end ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify
