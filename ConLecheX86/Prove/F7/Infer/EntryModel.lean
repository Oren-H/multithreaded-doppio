import ConLecheX86.Prove.F7.Knot
import ConLecheX86.M3b.Infer

open Kraken.X64

open ConLecheX86.Model ConLeche

namespace ConLecheX86.Prove.F7.Infer.Entry

open ConLecheX86.Prove.F7

/-- **The slot in the text's order**: the probe; a hit is the answer; a miss runs the body and puts its answer. -/
def slotI (probe : Handle → RM (Option Handle)) (put : Handle → Handle → RM Unit) (body : Handle → RM Handle)
    (i : Handle) : RM Handle := do
  match ← probe i with
  | some r => pure r
  | none => do
    let r ← body i
    put i r
    pure r

/-! ## The runs of `slotI` -/

section Runs

variable {probe : Handle → RM (Option Handle)} {put : Handle → Handle → RM Unit} {body : Handle → RM Handle}
  {i r : Handle} {σ σ₁ σ₂ σ₃ : RState}

theorem slotI_hit (hp : probe i σ = .ok (some r, σ₁)) : slotI probe put body i σ = .ok (r, σ₁) := by
  simp [slotI, hp, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]

theorem slotI_miss (hp : probe i σ = .ok (none, σ₁)) (hb : body i σ₁ = .ok (r, σ₂))
    (hu : put i r σ₂ = .ok ((), σ₃)) : slotI probe put body i σ = .ok (r, σ₃) := by
  simp [slotI, hp, hb, hu, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]

end Runs

end ConLecheX86.Prove.F7.Infer.Entry
