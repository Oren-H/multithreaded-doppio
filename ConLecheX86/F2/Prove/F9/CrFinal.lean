import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model X86WP.Mech
open X86WP (XHost)

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

variable [XHost]

/-- **A clause of the ends dropped:** a contract met with its ends strengthened by a clause on the end's label
is met as it stands. -/
theorem meets_drop_clause {α : Type} {c : Contract α} {P : Int64 → Prop} {d : Nat} {e : Int64}
    (h : ({ c with ends := fun x t a s => c.ends x t a s ∧ P a } : Contract α).Meets d e) : c.Meets d e := by
  intro x R ra t hcall hargs hacc hstk
  refine eventually_weaken _ _ _ _ ?_ (h x R ra t hcall hargs hacc hstk)
  rintro st (hr | ⟨⟨he, _⟩, hany⟩)
  · exact Or.inl hr
  · exact Or.inr ⟨he, hany⟩

/-- `consts_resolve`'s C form from its X form. -/
theorem crTopC_of_X {e : Int64} (h : crTopX.Meets 0 e) : crTopC.Meets 0 e :=
  meets_drop_clause (c := crTopC) (P := fun a => a = Kraken.Labels.label! "cl_exhausted") h

end ConLecheX86.F2.Prove.F9.Cr
