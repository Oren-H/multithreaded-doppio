module

public import ConLecheX86.F2.Model2.Copy2
public import ConLecheX86.M3c.Link.Readers
public import ConLecheX86.M4b.Proof.Facts.Rel

@[expose] public section

set_option autoImplicit false

/-! ## M3c `Link.Readers` -/

namespace ConLecheX86.Link.M3c
open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link Std.WP
open scoped Lean.Order

variable {P env : Env} {fe : EnvV} {s₀ : RState}

/-- `M3c.rd_intern_runs` (`Link/Readers`) at the second form. -/
theorem rd_intern_runsF2 {v : Node} {Q : Store → H → Prop} (hs : KOKL P env fe s₀)
    (hk : s₀.store.KidsOK v) (hq : ∀ st' r, s₀.store.intern2 v = some (r, st') → Q st' r) :
    Runs P env fe s₀ (liftW (·.intern2 v)) Q := by
  intro r s' h
  obtain ⟨st', hi, rfl⟩ := liftW_ok.mp h
  exact ⟨rd_kok_internF2 hs hk hi, (intern2_spec hs.wf hk hi).2.1, hq st' r hi⟩

end ConLecheX86.Link.M3c

/-! ## M4b `Proof/Facts/Rel` -/

namespace ConLecheX86.Link.Ind.Facts
open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

section
variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-- `Ind.Facts.RelAux.internFVar_run` at the second form. -/
theorem RelAux.internFVar_runF2 {s s' : σ} {i : Nat} {ty fv : Handle} {tyP : Expr} (hok : StateOK s)
    (ht : (IndCtx.store s).decodeE ty = some tyP)
    (hr : (Ind.internEF2 (.fvar i ty) : AM σ Handle) s = .ok (fv, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE fv = some (.fvar i tyP) := by
  have hk : (IndCtx.store s).KidsOK (.e (.fvar i ty)) := by
    show ((IndCtx.store s).decodeE ty).isSome = true
    rw [ht]; rfl
  obtain ⟨p, hi⟩ := RelAux.intern_stepF2 hok hk hr
  have hN := (Link.intern2_spec hok.wf hk hi).2.2.1
  refine ⟨p, ?_⟩
  rw [Link.decodeE_view_lt (Link.viewE_of_node hN) (p.ok.wf.kids_lt hN)]
  simp [decodeE_ext p.ext ht]

end

end ConLecheX86.Link.Ind.Facts
