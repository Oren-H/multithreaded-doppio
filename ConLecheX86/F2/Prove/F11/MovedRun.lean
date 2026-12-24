import ConLecheX86.F2.Models.Moved
import ConLecheX86.Prove.F11.OpenRun

set_option autoImplicit false

open ConLecheX86.Model
open ConLecheX86.Prove.F11.OpenRun (bind_ok bind_run pure_ok)

namespace ConLecheX86.F2.Prove.F11.MovedRun

variable {α : Type} {q : Nat} {x' : Handle} {c : RM α} {s s' s₁ : RState} {r : α}

/-- The state with `x'` set open at `q`. -/
def setAt (q : Nat) (x' : Handle) (s : RState) : RState := { s with store := s.store.withCtx (s.store.ctx.set q x') }

/-- What is open is as in `s`. -/
def backTo (s s₁ : RState) : RState := { s₁ with store := s₁.store.withCtx s.store.ctx }

theorem setCtx_run (G : List Handle) (s : RState) : setCtx G s = .ok ((), { s with store := s.store.withCtx G }) := rfl

theorem withSet_run (h : withSet q x' c s = .ok (r, s')) : ∃ s₁, c (setAt q x' s) = .ok (r, s₁) ∧ s' = backTo s s₁ := by
  unfold withSet at h
  obtain ⟨a, σ, h1, h2⟩ := bind_ok h
  clear h
  obtain ⟨rfl, rfl⟩ : a = s ∧ σ = s := Prod.mk.inj (Except.ok.inj h1.symm)
  rw [bind_run (setCtx_run _ _)] at h2
  obtain ⟨b, s₁, h3, h4⟩ := bind_ok h2
  rw [bind_run (setCtx_run _ _)] at h4
  obtain ⟨rfl, rfl⟩ := pure_ok h4
  exact ⟨s₁, h3, rfl⟩

theorem withSet_of (h : c (setAt q x' s) = .ok (r, s₁)) : withSet q x' c s = .ok (r, backTo s s₁) := by
  unfold withSet
  rw [bind_run (show (get : RM RState) s = .ok (s, s) from rfl), bind_run (setCtx_run _ _)]
  show (c >>= _) (setAt q x' s) = _
  rw [bind_run h, bind_run (setCtx_run _ _)]
  rfl

end ConLecheX86.F2.Prove.F11.MovedRun
