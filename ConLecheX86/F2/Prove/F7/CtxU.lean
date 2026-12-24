import ConLecheX86.F2.Prove.F7.CtxM
import ConLecheX86.F2.Prove.F7.CtxF2

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.F2.Prove.F7

def RunsTo {α : Type} (G : List Handle) (E : Except Stop (α × RState)) (c : RM α) (σ : RState) : Prop :=
  (E = c σ ∧ σ.store.ctx = G) ∨ E = under G c σ

section
variable {α β : Type} {G : List Handle} {E : Except Stop (α × RState)} {c c' : RM α} {σ σ₁ : RState}

theorem RunsTo.here (c : RM α) (σ : RState) : RunsTo σ.store.ctx (c σ) c σ := .inl ⟨rfl, rfl⟩

/-- Steps that open nothing. -/
theorem RunsTo.go (h : RunsTo G E c σ) (he : c σ = c' σ₁) (hx : σ.store.Ext σ₁.store) : RunsTo G E c' σ₁ := by
  rcases h with ⟨h1, h2⟩ | h1
  · exact .inl ⟨h1.trans he, hx.ctx.trans h2⟩
  · exact .inr (h1.trans (under_congr he))

/-- **An opening of the machine**: from here on the body, with the new variable open. -/
theorem RunsTo.opened {W : Store → Prop} {op : Nat → Handle → Bool → RM Handle} (hop : OpenOK W op) {d : Nat} {T v : Handle} {f : Bool} {body : Handle → RM α}
    (h : RunsTo G E (withOpenG op d T body f) σ) (hs : σ.strict = false) (hw : W σ.store) (hT : (σ.store.viewE? T).isSome)
    (hr : openC op d T f σ = .ok (v, σ₁)) : RunsTo G E (body v) (putCtx σ₁ (ctxAt d v σ.store.ctx)) := by
  have h2 := withOpenG_eq hop (body := body) hs hw hT hr
  rcases h with ⟨h1, rfl⟩ | h1
  · exact .inr (h1.trans h2)
  · exact .inr (h1.trans (under_step h2))

/-- **The end**: the answer, and `G` open again. -/
theorem RunsTo.done {a : α} (h : RunsTo G E c σ) (hc : c σ = .ok (a, σ₁)) (hx : σ.store.Ext σ₁.store) : E = .ok (a, putCtx σ₁ G) := by
  rcases h with ⟨h1, h2⟩ | h1
  · rw [h1, hc, ← h2, ← hx.ctx, putCtx_self]
  · rw [h1, under_ok hc]

end

end ConLecheX86.F2.Prove.F7
