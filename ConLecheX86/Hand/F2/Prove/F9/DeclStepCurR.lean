import ConLecheX86.Hand.F2.Prove.F9.DeclStepInlR

open Kraken.X64

namespace ConLecheX86.F2.Prove.F9.Cur

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

variable {C : CoreI} {K : ColdI C}

theorem liftC_cur {α : Type} {m : WM C.CS α} {σ σ' : DS C} {a : α} (h : liftC C m σ = .ok (a, σ')) :
    σ'.cur = σ.cur := by
  unfold liftC at h
  split at h
  · cases h; rfl
  · cases h

theorem installH_cur {c : CInfoH} {σ σ' : DS C} (h : installH C c σ = .ok ((), σ')) : σ'.cur = σ.cur := by
  simp only [installH, Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  rfl

theorem installBasisH_cur {c : CInfoH} {σ σ' : DS C} (h : installBasisH C c σ = .ok ((), σ')) :
    σ'.cur = σ.cur := by
  unfold installBasisH at h
  split at h
  · cases h
  · exact installH_cur h

theorem quotM_cur {k : QuotKind} {cv : CValH} {σ σ' : DS C} (h : quotM C K k cv σ = .ok ((), σ')) :
    σ'.cur = σ.cur := by
  unfold quotM at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl) | (have e := installBasisH_cur h; exact e)

/-- The inductive arm's fold of installs keeps the cursor. -/
theorem foldInstall_cur :
    ∀ (L : List CInfoH) (s s2 : DS C),
      L.foldlM (m := Except Exit) (fun (s : DS C) c =>
        match installH C c s with
        | .ok ((), s') => Except.ok s'
        | .error e => Except.error e) s = .ok s2 → s2.cur = s.cur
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
      exact (foldInstall_cur L s1 s2 h).trans (installH_cur hc)

theorem checkConstantValM_cur {cv : CValH} {a b c : Bool} {σ σ' : DS C}
    (h : checkConstantValMR C K cv a b c σ = .ok ((), σ')) : σ'.cur = σ.cur := by
  unfold checkConstantValMR at h
  exact liftC_cur h

theorem valueM_cur {cv : CValH} {v : Handle} {σ σ' : DS C} (h : valueMR C K cv v σ = .ok ((), σ')) :
    σ'.cur = σ.cur := by
  unfold valueMR at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)

theorem defnM_cur {cv : CValH} {v : Handle} {hint : ReducibilityHint} {σ σ' : DS C}
    (h : defnMR C K cv v hint σ = .ok ((), σ')) : σ'.cur = σ.cur := by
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
            have e6 : σ6.cur = σ5.cur := by
              split at h6
              · exact pinC_cur h6
              · cases h6; rfl
            have e5 : σ5.cur = σ4.cur := by
              split at h5
              · exact pinC_cur h5
              · cases h5; rfl
            have e4 : σ4.cur = σ3.cur := by
              split at h4
              · exact liftC_cur h4
              · cases h4; rfl
            have e3 : σ3.cur = σ2.cur := by
              split at h3
              · exact liftC_cur h3
              · cases h3; rfl
            rw [installH_cur h, e6, e5, e4, e3, valueM_cur h2, checkConstantValM_cur h1]

theorem opaqueM_cur {cv : CValH} {v : Handle} {σ σ' : DS C} (h : opaqueMR C K cv v σ = .ok ((), σ')) :
    σ'.cur = σ.cur := by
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
        have e3 : σ3.cur = σ2.cur := by
          split at h3
          · exact liftC_cur h3
          · cases h3; rfl
        rw [installH_cur h, e3, valueM_cur h2, checkConstantValM_cur h1]

theorem axiomM_cur {cv : CValH} {σ σ' : DS C} (h : axiomMR C K cv σ = .ok ((), σ')) : σ'.cur = σ.cur := by
  unfold axiomMR at h
  split at h
  next => exact quotM_cur h
  next =>
    split at h
    next => cases h
    next σ1 h1 =>
      rw [← checkConstantValM_cur h1]
      dsimp only at h
      repeat' split at h
      all_goals first | (cases h; done) | (cases h; rfl) | exact installH_cur h

theorem propM_cur {cvF2 : CValH} {σ σ' : DS C} (h : propMF2 C cvF2 σ = .ok ((), σ')) : σ'.cur = σ.cur := by
  unfold propMF2 at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)

theorem thmM_cur {cvF2 : CValH} {v : Handle} {σ σ' : DS C} (h : thmMRF2 C K cvF2 v σ = .ok ((), σ')) :
    σ'.cur = σ.cur := by
  unfold thmMRF2 at h
  split at h
  next => cases h
  next σ1 h1 =>
    split at h
    next => cases h
    next σ2 h2 =>
      split at h
      next => cases h
      next σ3 h3 =>
        rw [installH_cur h, valueM_cur h3,
          propM_cur h2, checkConstantValM_cur h1]

theorem indArmH_cur {b : List CInfoH} {nP : Nat} {σ σ' : DS C} (h : indArmHRF2 C K b nP σ = .ok ((), σ')) :
    σ'.cur = σ.cur := by
  unfold indArmHRF2 at h
  split at h
  next => cases h
  next L Q c' _ =>
    dsimp only at h
    split at h
    next => cases h
    next σ₂ h2 =>
      cases h
      have e := foldInstall_cur L _ σ₂ h2
      exact e

/-- **The front's state has the cursor at the arena's first node.** -/
theorem frontH_cur {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray} {prep : Store → Array DeclH → Array DeclH → Except Exit (Array DeclH)}
    {init : Nat → Store → C.CS} {b pb : ByteArray} {σ : DS C} {ds : List DeclH} (h : frontHF2 C rd room cap preB prep init b pb = .ok (σ, ds)) : σ.cur = 2 := by
  unfold frontHF2 at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)

/-- **The cursor behind a record.** -/
def curNext : DeclH → Handle → Handle
  | .defnDecl cv v _, c => max c (max cv.type v)
  | .thmDecl cv v, c => max c (max cv.type v)
  | .opaqueDecl cv v, c => max c (max cv.type v)
  | _, c => c

theorem kind_cur {r : DeclH} {σ σ' : DS C} (h : (kindPartsHRF2 C K (indArmHRF2 C K)).kind r σ = .ok ((), σ')) : σ'.cur = curNext r σ.cur := by
  cases r with
  | defnDecl cv v hint => exact defnM_cur (C := C) (K := K) (σ := markM C cv v σ) h
  | thmDecl cv v => exact thmM_cur (C := C) (K := K) (σ := markM C cv v σ) h
  | opaqueDecl cv v => exact opaqueM_cur (C := C) (K := K) (σ := markM C cv v σ) h
  | axiomDecl cv => exact axiomM_cur h
  | quotDecl k cv => exact quotM_cur h
  | indDecl b nP => exact indArmH_cur h

theorem declStep_cur {front : ByteArray → ByteArray → Except Exit (DS C × List DeclH)} {r : DeclH} {σ σ' : DS C}
    (h : declStep (thePartsRF2 C K (indArmHRF2 C K) front) r σ = .ok ((), σ')) : σ'.cur = curNext r σ.cur := by
  obtain ⟨_, hg, hk, -, -, -⟩ := declStep_inv h
  exact (kind_cur hk).trans (congrArg (curNext r) (pinC_cur hg))

end ConLecheX86.F2.Prove.F9.Cur
