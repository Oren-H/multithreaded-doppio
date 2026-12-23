import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F7.KnotWc

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.F2.Prove.F7.KnotRefl

/-- **The model's `defeq` on an equal pair**: the knot's `defeq` slot at level `f + 1` answers `true` and leaves
the state as it was. -/
theorem km_defeq_refl (L2 : Lim2) :
    ∀ fe f e d a σ, (ConLecheX86.F2.Prove.F7.KnotWc.Km L2 fe (f + 1) e).defeq d a a σ = .ok (true, σ) := by
  intro fe f e d a σ
  rw [ConLecheX86.F2.Prove.F7.KnotWc.m3_defeq_slot]
  simp only [memoB, beq_self_eq_true, ↓reduceIte]
  rfl

end ConLecheX86.F2.Prove.F7.KnotRefl
