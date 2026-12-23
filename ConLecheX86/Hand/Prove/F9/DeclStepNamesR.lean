import ConLecheX86.Prove.F9.DeclStepNames
import ConLecheX86.Hand.Model.ResolveMark

open Kraken.X64

namespace ConLecheX86.Prove.Cap16.Names

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

section Writers

variable {C : CoreI} {K : ColdI C}

theorem checkConstantValM_envR {cv : CValH} {a b c : Bool} {σ σ' : DS C}
    (h : checkConstantValMR C K cv a b c σ = .ok ((), σ')) : σ'.env = σ.env := by
  unfold checkConstantValMR at h
  exact liftC_env h

theorem valueM_envR {cv : CValH} {v : Handle} {σ σ' : DS C} (h : valueMR C K cv v σ = .ok ((), σ')) :
    σ'.env = σ.env := by
  unfold valueMR at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)

end Writers

section Step

variable {C : CoreI} {K : ColdI C}

theorem defnM_namesR {cv : CValH} {v : Handle} {hint : ReducibilityHint} {σ σ' : DS C}
    (h : defnMR C K cv v hint σ = .ok ((), σ')) : NamesIn [cv.name] σ σ' := by
  unfold defnMR at h
  split at h
  next => cases h
  next σ1 h1 =>
    split at h
    next => cases h
    next σ2 h2 =>
      dsimp only at h
      split at h
      next => cases h
      next σ3 h3 =>
        split at h
        next => cases h
        next σ4 h4 =>
          split at h
          next => cases h
          next σ5 h5 =>
          split at h
          next => cases h
          next σ6 h6 =>
            have e6 : σ6.env = σ5.env := by
              split at h6
              · exact pinC_env h6
              · cases h6; rfl
            have e5 : σ5.env = σ4.env := by
              split at h5
              · exact pinC_env h5
              · cases h5; rfl
            have e4 : σ4.env = σ3.env := by
              split at h4
              · exact liftC_env h4
              · cases h4; rfl
            have e3 : σ3.env = σ2.env := by
              split at h3
              · exact liftC_env h3
              · cases h3; rfl
            refine NamesIn.trans (NamesIn.of_env_eq ?_) (installH_names h (by simp [CInfoH.cv]))
            rw [e6, e5, e4, e3, valueM_envR h2, checkConstantValM_envR h1]

theorem opaqueM_namesR {cv : CValH} {v : Handle} {σ σ' : DS C} (h : opaqueMR C K cv v σ = .ok ((), σ')) :
    NamesIn [cv.name] σ σ' := by
  unfold opaqueMR at h
  split at h
  next => cases h
  next σ1 h1 =>
    split at h
    next => cases h
    next σ2 h2 =>
      dsimp only at h
      split at h
      next => cases h
      next σ3 h3 =>
        have e3 : σ3.env = σ2.env := by
          split at h3
          · exact liftC_env h3
          · cases h3; rfl
        refine NamesIn.trans (NamesIn.of_env_eq ?_) (installH_names h (by simp [CInfoH.cv]))
        rw [e3, valueM_envR h2, checkConstantValM_envR h1]

theorem axiomM_namesR (hq : QuotNamesOK K) {cv : CValH} {σ σ' : DS C}
    (hwf : (C.store σ.core).WF ∨ ∀ q, K.quotPinHitH (C.store σ.core) q cv ≠ some true)
    (h : axiomMR C K cv σ = .ok ((), σ')) : NamesIn [cv.name] σ σ' := by
  unfold axiomMR at h
  split at h
  next => exact quotM_names hq hwf h
  next =>
    split at h
    next => cases h
    next σ1 h1 =>
      have e1 : σ1.env = σ.env := checkConstantValM_envR h1
      dsimp only at h
      refine NamesIn.trans (NamesIn.of_env_eq e1) ?_
      repeat' split at h
      all_goals first
        | (cases h; exact NamesIn.of_consts_eq rfl)
        | (cases h; done)
        | exact installH_names h (by simp [CInfoH.cv])

end Step

end ConLecheX86.Prove.Cap16.Names
