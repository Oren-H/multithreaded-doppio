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

end

end ConLecheX86.Link.Ind.Facts
