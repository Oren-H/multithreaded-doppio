import ConLecheX86.Prove.Walk.AbsModel
import ConLecheX86.M3k.ContextRen
import ConLecheX86.M3k.CtxSwitch
import ConLecheX86.M3a.AbstractLink

namespace ConLecheX86.Prove.Walk

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

/-- The model cuts wherever the header's F_FVAR test cuts. -/
theorem absCut_of_fvCut {st : Store} {d : Nat} {h : Handle} (hc : fvCut st h = true) : absCut st d h = true := by
  simp only [absCut, hc, Bool.true_or]

/-- A term is one with nothing open too. -/
theorem some_plain {st : Store} (hwf : st.WF) {h : Handle} (hd : (st.decodeE h).isSome) : ((st.withCtx []).decodeE h).isSome := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨E', hE'⟩ := decodeE_some (G := st.ctx) hwf hE []
  rw [hE']; rfl

/-- **The walks' cut, by the numbers in the nodes**: a term that is cut has no variable from `d` on, and no named one. -/
theorem absCut_low {st : Store} (hwf : st.WF) {h : Handle} {E : Expr} {d : Nat} (hd : (st.withCtx []).decodeE h = some E) (hc : absCut st d h = true) :
    E.fvarB ≤ d ∧ E.fvarB ≤ 2 ^ 29 := by
  have hf : fvrOf (st.withCtx []) h = fvrOf st h := by unfold fvrOf; rfl
  have hv : fvCut (st.withCtx []) h = fvCut st h := rfl
  have hc' : absCut (st.withCtx []) d h = true := by unfold absCut at hc ⊢; rw [hf, hv]; exact hc
  refine ⟨absCut_range rfl (wf_withCtx hwf []) hd hc', ?_⟩
  rw [Expr.fvarB_eq]
  unfold absCut at hc'
  rcases Bool.or_eq_true_iff.mp hc' with h1 | h2
  · rw [Expr.hasFvar_eq_false_iff.mp (fvCut_hasFvar (wf_withCtx hwf []) hd h1)]; exact Nat.zero_le _
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h2
    exact Nat.le_trans (fvrOf_range rfl hd h2.2) (by decide)

end ConLecheX86.Prove.Walk
