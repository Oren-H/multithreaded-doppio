import ConLecheX86.F2.Prove.F9.PinsC.NatOpCertify
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F1.Decl (DeclCells DeclRd)
open ConLecheX86.F2.Gen.HideBV

namespace ConLecheX86.F2.Prove.F9.PinsC.NatOpCertify

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.NatOpCertify

theorem code_eq_text : ConLecheX86.Prove.F9.PinsC.NatOpCertify.code = ConLecheX86.Text.F2.fn.nat_op_certify := by
  rfl

variable [XHost] (A : ArmsIR)

theorem nat_op_certify_meets_f2 {k : Nat} (T : Tables2)
    (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_op_certify k)
    (hK : ∀ wk V ci, A.K.natOpArmH wk V ci = NatPins.natOpArmHF2 A.C V ci ci.cv.name)
    (hP : PinsCIR A T) (hL : CoreLaws A.C) (hFL : FvLiftQ A) (hGS : GuardSpec A.C T)
    (hVal : ∀ x : AArgsR A RecK, RecOKR A x.d x.σ x.a → ∀ cv v hh, x.a.r = .defnDecl cv v hh →
      ((stOR A x.σ).decodeE v).isSome)
    (hG : (natOpGuardC T).Meets 0 (Kraken.Labels.label! "nat_op_guard"))
    (hS : (substConst0C T).Meets 0 (Kraken.Labels.label! "subst_const0"))
    (hD : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq")) :
    (natOpXCR A).Meets 0 (Kraken.Labels.label! "nat_op_certify") :=
  natOpCertify_meets_code A T (code_eq_text ▸ hk) hK hP hL hFL hGS hVal hG hS hD

end ConLecheX86.F2.Prove.F9.PinsC.NatOpCertify
