import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F9.PinsC.ByteOpClosed

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms

namespace ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify

theorem code_eq_text : code = ConLecheX86.Text.Version37.fn.byte_op_certify := by rfl

/-- `byteOpCertify_meets` at the text's routine. -/
theorem byte_op_certify_meets [XHost] (A : ArmsIR) {k : Nat} (T : Tables2)
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.byte_op_certify k)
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
  byteOpCertify_meets A T (code_eq_text ▸ hk) hK hP hL hFL hBA hNL hLN hTW hEF hS hD

end ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify
