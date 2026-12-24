-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.Prove.F11.G4.P2Spec
import ConLecheX86.Prove.F7.KFacts
open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.Part190.Mt190Pre

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4

/-- A `pure` that returned: the value and the state are the ones that went in. -/
theorem am_pure_ok {α : Type} {a b : α} {s s' : RState}
    (h : (pure a : AM RState α) s = Except.ok (b, s')) : b = a ∧ s' = s := by
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- A bind that returned: both halves returned. -/
theorem am_bind_ok {α β : Type} {x : AM RState α} {f : α → AM RState β} {s s' : RState} {b : β}
    (h : (x >>= f) s = Except.ok (b, s')) :
    ∃ a s₁, x s = Except.ok (a, s₁) ∧ f a s₁ = Except.ok (b, s') := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok p => obtain ⟨a, s₁⟩ := p; intro h; exact ⟨a, s₁, rfl, h⟩

/-! ## `targetMajorAt`'s answer -/

/-! ## The obligation of the entry region -/

end ConLecheX86.Prove.F11.G4.Part190.Mt190Pre
