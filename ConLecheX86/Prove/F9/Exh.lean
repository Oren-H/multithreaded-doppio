import ConLecheX86.Prove.F0.GiveUp

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost)

namespace ConLecheX86.Prove.F9.Exh

/-- **The X sibling of a contract**: every field of `c`; its `ends` with the clause `a = cl_exhausted`. -/
def exh [XHost] {α : Type} (c : Contract α) : Contract α :=
  { c with ends := fun x t a s => c.ends x t a s ∧ a = Kraken.Labels.label! "cl_exhausted" }

/-- **The C form from the X form**: a contract met with the stronger ends is met with the weaker ones. -/
theorem meets_of_exh [XHost] {α : Type} {c : Contract α} {d : Nat} {e : Int64} (h : (exh c).Meets d e) :
    c.Meets d e := by
  intro x R ra t hcall hargs hacc hstk
  exact eventually_weaken _ _ _ _ (fun _ hst => hst.imp id fun h' => ⟨h'.1.1, h'.2⟩)
    (h x R ra t hcall hargs hacc hstk)

end ConLecheX86.Prove.F9.Exh
