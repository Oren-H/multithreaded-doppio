import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.F7.KnotWc
import ConLecheX86.F2.Prove.F7.DefeqE

open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLeche

namespace ConLecheX86.F2.Prove.F7.KnotWc

/-- The model's knot answers the eager slot by the eager tower's defeq slot (`defeq_e_meets`'s `hKE`). -/
theorem km_defeqE (L2 : Lim2) :
    ∀ fe n e d a b, (Km L2 fe n e).defeqE d a b = (Km L2 fe n true).defeq d a b := by
  intro fe n e d a b
  show (knotHF2 L2 fe (m3BodiesU5F2 L2 fe) n e).defeqE d a b
    = (knotHF2 L2 fe (m3BodiesU5F2 L2 fe) n true).defeq d a b
  rw [ConLecheX86.F2.Prove.F7.knotH_defeqE]

variable [XHost] {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)

end ConLecheX86.F2.Prove.F7.KnotWc
