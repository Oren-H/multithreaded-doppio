import ConLecheX86.Prove.F9.DeclTbl30
import ConLecheX86.Prove.F9.DeclKindX
import ConLecheX86.Prove.F9.CcvTier
import ConLecheX86.Prove.F9.ArmsWholeFacts
import ConLecheX86.Prove.F9.ArmsWholeRead
import ConLecheX86.Prove.F9.ArmsWholeStated
import ConLecheX86.Compose.Bridge.BasisNames
import ConLecheX86.Compose.ValueFamilyM
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.Check.Statement2

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.View
open ConLecheX86.Prove.F9.IfaceWhole
open ConLecheX86.Prove.F9.Exh (exh)
open ConLecheX86.Prove.F9.Pin (PinsOK)
open ConLecheX86.Model (DeclH)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F9.Decl (Iface basisC factsC)

namespace ConLecheX86.Compose.Supply.CallsXFam

variable [XHost]

/-! ## `decl_kind` and `decl_step` at a family -/

/-- **`decl_step`'s X contract at every call of an interface family**, from the one placement of its code,
`decl_gate` at its X contract at the same call, and the two checks `decl_step` calls, each at that call's interface.
One application of `Tbl30.declStepX_meets_code` per call. -/
theorem stepX_at_family (IM : CallArgs → Iface) {k : Nat}
    (hk : XInfixAt ConLecheX86.Prove.F9.Decl.Step.code k)
    (hgate : ∀ a, (ConLecheX86.Prove.F9.ArmX.gateXC (IM a)).Meets 0 (Kraken.Labels.label! "decl_gate"))
    (hbasis : ∀ a, (basisC (IM a)).Meets 0 (Kraken.Labels.label! "basis_names_ok"))
    (hfacts : ∀ a, (factsC (IM a)).Meets 0 (Kraken.Labels.label! "env_facts_ok")) :
    ∀ a, (ConLecheX86.Prove.F9.ArmX.stepXC (IM a)).Meets 0
      (Kraken.Labels.label! "decl_step") :=
  fun a => ConLecheX86.Prove.F9.Decl.Tbl30.declStepX_meets_code (IM a) hk (hgate a) (hbasis a) (hfacts a)

end ConLecheX86.Compose.Supply.CallsXFam

/-! ## Axioms, read on this commit -/
