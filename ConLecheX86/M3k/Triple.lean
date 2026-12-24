-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module
public import ConLecheX86.M3k.Spec

public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model Std.WP
open scoped Lean.Order

theorem rm_bind_run {α β : Type} {x : RM α} {f : α → RM β} {s₀ s' : RState} {b : β}
    (h : (x >>= f) s₀ = .ok (b, s')) : ∃ a s₁, x s₀ = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  simp only [bind, StateT.bind] at h
  cases hx : x s₀ with
  | error e => rw [hx] at h; cases h
  | ok p =>
    obtain ⟨a, s₁⟩ := p
    rw [hx] at h
    exact ⟨a, s₁, rfl, h⟩

/-- con-ron `AM.of_run` at `RM`: a triple read back at one successful run. -/
theorem RM.of_run {α : Type} {prog : RM α} {s s' : RState} {a : α}
    {P : RState → Prop} {Q : α → RState → Prop}
    (hp : P s) (h : prog s = .ok (a, s'))
    (hwp : ⦃fun s => P s⦄ prog ⦃fun r s'' => Q r s''; ⊤⦄) : Q a s' := by
  have hs := hwp.le_wp s hp
  rw [StateT.wp_apply_eq, StateT.run, h, Except.wp_apply_eq, Lean.Order.pushExcept_ok] at hs
  exact hs

/-- con-ron `AM.triple_of_run` at `RM`: a triple from a statement about every successful run. -/
theorem RM.triple_of_run {α : Type} {prog : RM α} {P : RState → Prop}
    {Q : α → RState → Prop}
    (h : ∀ (s : RState) (a : α) (s' : RState), P s → prog s = .ok (a, s') → Q a s') :
    ⦃fun s => P s⦄ prog ⦃fun r s'' => Q r s''; ⊤⦄ := by
  refine ⟨fun s hp => ?_⟩
  rw [StateT.wp_apply_eq, StateT.run, Except.wp_apply_eq]
  cases hr : prog s with
  | error e =>
    rw [Lean.Order.pushExcept_error, Lean.Order.top_apply, Lean.Order.top_prop_eq]; trivial

  | ok p => exact h s p.1 p.2 hp hr

/-- con-ron `triple_seq` at `RM`: **sequencing at a pinned state**; the first stage's facts are named by
its postcondition and the continuation is proved at every state they hold of. -/
theorem triple_seq {α β : Type} {x : RM α} {f : α → RM β} {s₀ : RState}
    {Q : α → RState → Prop} {R : β → RState → Prop}
    (hx : ⦃fun s => s = s₀⦄ x ⦃fun a s => Q a s; ⊤⦄)
    (hf : ∀ a s₁, Q a s₁ → ⦃fun s => s = s₁⦄ f a ⦃fun b s => R b s; ⊤⦄) :
    ⦃fun s => s = s₀⦄ (x >>= f) ⦃fun b s => R b s; ⊤⦄ :=
  triple_iff_run.mpr fun b s' h => by
    obtain ⟨a, s₁, h1, h2⟩ := rm_bind_run h
    exact triple_iff_run.mp (hf a s₁ (triple_iff_run.mp hx a s₁ h1)) b s' h2

/-- con-ron `triple_mono` at `RM`: **the consequence rule at a pinned state**. -/
theorem triple_mono {α : Type} {x : RM α} {s₀ : RState}
    {Q Q' : α → RState → Prop}
    (h : ⦃fun s => s = s₀⦄ x ⦃fun r s => Q r s; ⊤⦄)
    (hq : ∀ r s, Q r s → Q' r s) :
    ⦃fun s => s = s₀⦄ x ⦃fun r s => Q' r s; ⊤⦄ :=
  triple_iff_run.mpr fun r s' hr => hq r s' (triple_iff_run.mp h r s' hr)

/-- con-ron `triple_pure_post` at `RM`: **a `pure` exit**. -/
theorem triple_pure_post {α : Type} {s₀ : RState} {v : α}
    {Q : α → RState → Prop} (h : Q v s₀) :
    ⦃fun s => s = s₀⦄ (pure v : RM α) ⦃fun r s => Q r s; ⊤⦄ :=
  triple_iff_run.mpr fun r s' hr => by
    cases hr; exact h

theorem triple_stop {α : Type} {s₀ : RState} {e : Stop}
    {Q : α → RState → Prop} :
    ⦃fun s => s = s₀⦄ (throw e : RM α) ⦃fun r s => Q r s; ⊤⦄ :=
  triple_iff_run.mpr fun _ _ h => nomatch h

/-- **Reading the state**: a triple for `f s₀` is a triple for `get >>= f` at `s₀`. -/
theorem triple_get_bind {α : Type} {s₀ : RState} {f : RState → RM α}
    {Q : α → RState → Prop}
    (h : ⦃fun s => s = s₀⦄ f s₀ ⦃fun r s => Q r s; ⊤⦄) :
    ⦃fun s => s = s₀⦄ (get >>= f) ⦃fun r s => Q r s; ⊤⦄ :=
  triple_iff_run.mpr fun r s' hr => by
    obtain ⟨a, s₁, h1, h2⟩ := rm_bind_run hr
    cases h1
    exact triple_iff_run.mp h r s' h2

/-- **Writing the state**: `modify g` at `s₀` returns `()` at `g s₀`. -/
theorem triple_modify {s₀ : RState} {g : RState → RState}
    {Q : Unit → RState → Prop} (h : Q () (g s₀)) :
    ⦃fun s => s = s₀⦄ (modify g : RM Unit) ⦃fun r s => Q r s; ⊤⦄ :=
  triple_iff_run.mpr fun r s' hr => by
    cases hr; exact h

/-- **A branch on a decided condition**: one triple per side. -/
theorem triple_ite {α : Type} {s₀ : RState} {c : Prop} [Decidable c] {x y : RM α}
    {Q : α → RState → Prop}
    (hx : c → ⦃fun s => s = s₀⦄ x ⦃fun r s => Q r s; ⊤⦄)
    (hy : ¬ c → ⦃fun s => s = s₀⦄ y ⦃fun r s => Q r s; ⊤⦄) :
    ⦃fun s => s = s₀⦄ (if c then x else y) ⦃fun r s => Q r s; ⊤⦄ := by
  by_cases h : c
  · rw [ite_cond_eq_true _ _ (eq_true h)]; exact hx h
  · rw [ite_cond_eq_false _ _ (eq_false h)]; exact hy h

end ConLecheX86.Link
