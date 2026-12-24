module

public import ConLecheX86.F2.Model2.Copy1
public import ConLecheX86.F2.Model2.RepairC2Back
public import ConLecheX86.F2.Models.AliasBlk

@[expose] public section

namespace ConLecheX86.Link.Ind
open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-- `Ind.intern_run'_sp` (`StructParts`) at the second form, at the alias. -/
theorem intern_run'_spMkBF2 {s s' : σ} {v : Node} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hrun : Ind.internMkF2 v s = .ok (h, s')) :
    (IndCtx.store s).internC2 v = some (h, IndCtx.store s') ∧ PStep s s' := by
  unfold Ind.internMkF2 at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hst1, hs1⟩ := getStore_ok' h1
  rw [hst1, hs1] at h2
  revert h2
  cases hi : (IndCtx.store s).internC2 v with
  | none => intro h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨h₀, st'⟩ := p
    intro h2
    obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok h2
    have e2 := setStore_ok' h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    subst e2
    have hst : IndCtx.store (IndCtx.setStore s st') = st' := (hI (σ := σ)).store_set s st'
    obtain ⟨hwf', -, -, -⟩ := internC2_spec hok.wf hk hi
    exact ⟨by rw [hst], PStep.ofGrows' hok (Kept.intern_growsC2 hok.wf hk hi) hwf'⟩

end ConLecheX86.Link.Ind
