import ConLecheX86Text.Version14
import ConLecheX86.Hand.F2.Prove.Kept.ResWalkXMeets

open Kraken.X64

open X86WP X86WP.Mech

namespace ConLecheX86.F2.Prove.Kept.Fresh

variable [XHost]

theorem res_walk_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.res_walk k) (n : Nat) :
    (resWalkCB n).Meets 0 (Kraken.Labels.label! "res_walk") := by
  intro x R ra t hcall hargs hacc hstk
  refine eventually_weaken _ _ _ _ ?_ (X.resWalkXB_meets_text hk n x R ra t hcall hargs hacc hstk)
  rintro st (hr | ⟨⟨he, _⟩, hany⟩)
  · exact Or.inl hr
  · exact Or.inr ⟨he, hany⟩

end ConLecheX86.F2.Prove.Kept.Fresh
