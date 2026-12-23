import ConLecheX86.Prove.F9.DeclStepInl
import ConLecheX86.Hand.Model.ResolveMark

open Kraken.X64

namespace ConLecheX86.Prove.Cap16.Inl

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

variable {C : CoreI} {K : ColdI C}

theorem checkConstantValM_inlR {cv : CValH} {a b c : Bool} {σ σ' : DS C}
    (h : checkConstantValMR C K cv a b c σ = .ok ((), σ')) : σ'.inl = σ.inl := by
  unfold checkConstantValMR at h
  exact liftC_inl h

theorem valueM_inlR {cv : CValH} {v : Handle} {σ σ' : DS C} (h : valueMR C K cv v σ = .ok ((), σ')) :
    σ'.inl = σ.inl := by
  unfold valueMR at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)

theorem defnM_inlR {cv : CValH} {v : Handle} {hint : ReducibilityHint} {σ σ' : DS C}
    (h : defnMR C K cv v hint σ = .ok ((), σ')) : σ'.inl = σ.inl := by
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
            have e6 : σ6.inl = σ5.inl := by
              split at h6
              · exact pinC_inl h6
              · cases h6; rfl
            have e5 : σ5.inl = σ4.inl := by
              split at h5
              · exact pinC_inl h5
              · cases h5; rfl
            have e4 : σ4.inl = σ3.inl := by
              split at h4
              · exact liftC_inl h4
              · cases h4; rfl
            have e3 : σ3.inl = σ2.inl := by
              split at h3
              · exact liftC_inl h3
              · cases h3; rfl
            rw [installH_inl h, e6, e5, e4, e3, valueM_inlR h2, checkConstantValM_inlR h1]

theorem opaqueM_inlR {cv : CValH} {v : Handle} {σ σ' : DS C} (h : opaqueMR C K cv v σ = .ok ((), σ')) :
    σ'.inl = σ.inl := by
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
        have e3 : σ3.inl = σ2.inl := by
          split at h3
          · exact liftC_inl h3
          · cases h3; rfl
        rw [installH_inl h, e3, valueM_inlR h2, checkConstantValM_inlR h1]

theorem axiomM_inlR {cv : CValH} {σ σ' : DS C} (h : axiomMR C K cv σ = .ok ((), σ')) : σ'.inl = σ.inl := by
  unfold axiomMR at h
  split at h
  next => exact quotM_inl h
  next =>
    split at h
    next => cases h
    next σ1 h1 =>
      rw [← checkConstantValM_inlR h1]
      dsimp only at h
      repeat' split at h
      all_goals first | (cases h; done) | (cases h; rfl) | exact installH_inl h

end ConLecheX86.Prove.Cap16.Inl
