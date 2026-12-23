import ConLecheX86.Prove.F11.G4T.MajorOfModel
import ConLecheX86.Prove.F11.G4.P2Lemmas

open Kraken.X64

set_option linter.unusedSimpArgs false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Nest.SpineLink146

open ConLecheX86.Prove.F11

/-! ## Inverting a run of the tier monad (`AM σ = StateT σ (Except Exit)`) -/

section Monad

variable {E S α β : Type}

/-- A successful run of `m >>= f` is a successful run of `m` followed by one of `f`. -/
theorem bindOkInv {m : StateT S (Except E) α} {f : α → StateT S (Except E) β} {σ σ' : S} {v : β}
    (h : (m >>= f) σ = .ok (v, σ')) : ∃ w σ₁, m σ = .ok (w, σ₁) ∧ f w σ₁ = .ok (v, σ') := by
  have e : (m >>= f) σ = (do let p ← m σ; f p.1 p.2 : Except E (β × S)) := rfl
  rw [e] at h
  cases hm : m σ with
  | error _ => rw [hm] at h; cases h
  | ok p => rw [hm] at h; exact ⟨p.1, p.2, rfl, h⟩

/-- A successful run of `pure a` answers `a` and leaves the state. -/
theorem pureOkInv {a r : α} {σ σ' : S} (h : (pure a : StateT S (Except E) α) σ = .ok (r, σ')) :
    r = a ∧ σ' = σ := by
  have h' : (Except.ok (a, σ) : Except E (α × S)) = .ok (r, σ') := h
  injection h' with h2
  injection h2 with e1 e2
  exact ⟨e1.symm, e2.symm⟩

end Monad

section Spine

variable (T : TierI)

open ConLecheX86.Prove.F5.Spine (numArgsS_app numArgsS_other app_kids)
open ConLecheX86.Prove.F11.G4T.IbTargetMajorOf (tagOf_app tagOf_other viewApp_app)

/-- A handle whose spine count is defined is live. -/
theorem liveE_of_numArgsS {st : Store} {h : Handle} {n k : Nat} (hk : Red.numArgsS st h n = some k) :
    LiveE st h := by
  cases hv : st.viewE? h with
  | none => rw [Red.numArgsS, hv] at hk; cases hk
  | some v => show (st.viewE? h).isSome = true; rw [hv]; rfl

/-! ## The three results at the call site's fuel (`coreWalkFuel`) -/

end Spine

end ConLecheX86.Prove.F11.Nest.SpineLink146
