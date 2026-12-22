import ConLecheX86.M4b.RecCheck

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open ConLeche (CheckMode)
open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.Prove.F11.PartTpd

/-! ## 0. Runs of `AM σ` (the model's monad over any store state) -/

section Monad

variable {σ α β : Type}

/-- A bind whose first command succeeded runs on from the state it left. -/
theorem AM.bind_ok {m : AM σ α} {f : α → AM σ β} {s s₁ : σ} {v : α} (h : m s = .ok (v, s₁)) :
    (m >>= f) s = f v s₁ := by
  show (m s).bind (fun p => f p.1 p.2) = _
  rw [h]; rfl

end Monad

variable {σ : Type} [IndCtx σ]
variable (mode : CheckMode) (fe : EnvV) (d : Nat) (names : List Handle) (lvls : Handle)
  (holes pfvs : List Handle)

/-! ## 2. The shape equations -/

/-! ## 3. The loop's step and its exit, over `List.drop` -/

section Arms

variable {a b : Handle} {k : AM σ Bool}

end Arms

/-! ## 5. The two compositions a loop invariant needs -/

section Compose

variable {a b : Handle} {k : AM σ Bool}

end Compose

end ConLecheX86.Prove.F11.PartTpd
