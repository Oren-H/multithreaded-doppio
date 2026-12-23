import ConLecheX86.M4a.Real
import ConLecheX86.Prove.F9.IfaceWhole

open Kraken.X64

namespace ConLecheX86.Prove.Cap16.Inl

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

variable {C : CoreI} {K : ColdI C}

theorem liftC_inl {α : Type} {m : WM C.CS α} {σ σ' : DS C} {a : α} (h : liftC C m σ = .ok (a, σ')) :
    σ'.inl = σ.inl := by
  unfold liftC at h
  split at h
  · cases h; rfl
  · cases h

theorem pinC_inl {m : WM C.CS Pins.PinSt} {σ σ' : DS C} (h : pinC C m σ = .ok ((), σ')) :
    σ'.inl = σ.inl := by
  unfold pinC at h
  split at h
  · cases h; rfl
  · cases h

theorem installH_inl {c : CInfoH} {σ σ' : DS C} (h : installH C c σ = .ok ((), σ')) : σ'.inl = σ.inl := by
  simp only [installH, Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  rfl

theorem installBasisH_inl {c : CInfoH} {σ σ' : DS C} (h : installBasisH C c σ = .ok ((), σ')) :
    σ'.inl = σ.inl := by
  unfold installBasisH at h
  split at h
  · cases h
  · exact installH_inl h

theorem checkConstantValM_inl {cv : CValH} {a b c : Bool} {σ σ' : DS C}
    (h : checkConstantValM C K cv a b c σ = .ok ((), σ')) : σ'.inl = σ.inl := by
  unfold checkConstantValM at h
  exact liftC_inl h

theorem valueM_inl {cv : CValH} {v : Handle} {σ σ' : DS C} (h : valueM C K cv v σ = .ok ((), σ')) :
    σ'.inl = σ.inl := by
  unfold valueM at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)

theorem propM_inl {cv : CValH} {σ σ' : DS C} (h : propM C cv σ = .ok ((), σ')) : σ'.inl = σ.inl := by
  unfold propM at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)

theorem quotM_inl {k : QuotKind} {cv : CValH} {σ σ' : DS C} (h : quotM C K k cv σ = .ok ((), σ')) :
    σ'.inl = σ.inl := by
  unfold quotM at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl) | (have e := installBasisH_inl h; exact e)

theorem defnM_inl {cv : CValH} {v : Handle} {hint : ReducibilityHint} {σ σ' : DS C}
    (h : defnM C K cv v hint σ = .ok ((), σ')) : σ'.inl = σ.inl := by
  unfold defnM at h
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
            rw [installH_inl h, e6, e5, e4, e3, valueM_inl h2, checkConstantValM_inl h1]

theorem thmM_inl {cv : CValH} {v : Handle} {σ σ' : DS C} (h : thmM C K cv v σ = .ok ((), σ')) :
    σ'.inl = σ.inl := by
  unfold thmM at h
  split at h
  next => cases h
  next σ1 h1 =>
    split at h
    next => cases h
    next σ2 h2 =>
      split at h
      next => cases h
      next σ3 h3 =>
        rw [installH_inl h, valueM_inl h3, propM_inl h2, checkConstantValM_inl h1]

theorem opaqueM_inl {cv : CValH} {v : Handle} {σ σ' : DS C} (h : opaqueM C K cv v σ = .ok ((), σ')) :
    σ'.inl = σ.inl := by
  unfold opaqueM at h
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
        rw [installH_inl h, e3, valueM_inl h2, checkConstantValM_inl h1]

theorem axiomM_inl {cv : CValH} {σ σ' : DS C} (h : axiomM C K cv σ = .ok ((), σ')) : σ'.inl = σ.inl := by
  unfold axiomM at h
  split at h
  next => exact quotM_inl h
  next =>
    split at h
    next => cases h
    next σ1 h1 =>
      rw [← checkConstantValM_inl h1]
      dsimp only at h
      repeat' split at h
      all_goals first | (cases h; done) | (cases h; rfl) | exact installH_inl h

/-- The inductive arm's fold of installs keeps the inline handles. -/
theorem foldInstall_inl :
    ∀ (L : List CInfoH) (s s2 : DS C),
      L.foldlM (m := Except Exit) (fun (s : DS C) c =>
        match installH C c s with
        | .ok ((), s') => Except.ok s'
        | .error e => Except.error e) s = .ok s2 → s2.inl = s.inl
  | [], s, s2, h => by
    simp only [List.foldlM_nil] at h
    cases h
    rfl
  | c :: L, s, s2, h => by
    rw [List.foldlM_cons] at h
    cases hc : installH C c s with
    | error e =>
      rw [hc] at h
      cases h
    | ok p =>
      obtain ⟨⟨⟩, s1⟩ := p
      rw [hc] at h
      exact (foldInstall_inl L s1 s2 h).trans (installH_inl hc)

theorem indArmH_inl {b : List CInfoH} {nP : Nat} {σ σ' : DS C} (h : indArmH C K b nP σ = .ok ((), σ')) :
    σ'.inl = σ.inl := by
  unfold indArmH at h
  split at h
  next => cases h
  next L Q c' _ =>
    dsimp only at h
    split at h
    next => cases h
    next σ₂ h2 =>
      cases h
      have e := foldInstall_inl L _ σ₂ h2
      exact e

theorem kind_inl {r : DeclH} {σ σ' : DS C}
    (h : (kindPartsH C K (indArmH C K)).kind r σ = .ok ((), σ')) : σ'.inl = σ.inl := by
  unfold KindParts.kind at h
  split at h <;> (simp only [kindPartsH] at h; split at h) <;>
    first
      | (cases h; done)
      | exact defnM_inl h
      | exact thmM_inl h
      | exact opaqueM_inl h
      | exact axiomM_inl h
      | exact quotM_inl h
      | exact indArmH_inl h

theorem declStep_theParts_inl {front : ByteArray → ByteArray → Except Exit (DS C × List DeclH)} {r : DeclH}
    {σ σ' : DS C} (h : declStep (theParts C K (indArmH C K) front) r σ = .ok ((), σ')) : σ'.inl = σ.inl := by
  obtain ⟨_, hg, hk, -, -, -⟩ := declStep_inv h
  exact (kind_inl hk).trans (ConLecheX86.Prove.Cap16.Inl.pinC_inl hg)

theorem declStep_inl {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
    {preB : ByteArray} {r : (ConLecheX86.Model.theCheckerM3R rd room cap preB).Rec}
    {s s' : ConLecheX86.Prove.F9.IfaceWhole.St}
    (h : ConLecheX86.Model.declStep (ConLecheX86.Model.theCheckerM3R rd room cap preB) r s = .ok ((), s')) :
    s'.inl = s.inl :=
  declStep_theParts_inl h

end ConLecheX86.Prove.Cap16.Inl
