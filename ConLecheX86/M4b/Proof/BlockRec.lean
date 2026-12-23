-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module

public import ConLecheX86.M4b.Proof.BlockShape
public import ConLecheX86.M4b.Proof.Rel
public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Proof.Compat

@[expose] public section

namespace ConLecheX86.Link.Ind

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ] [IndLaw σ] {Pf : Env}

/-- con-ron `readLevelM`'s run, in the model: an accepting run leaves the state as it was and
answers the store's decode of the handle. -/
private theorem readLevelM_run_br' {s s' : σ} {h : Handle} {u : Level}
    (hrun : Ind.readLevelM h s = .ok (u, s')) :
    s' = s ∧ Store.decodeL (IndCtx.store s) h = some u := by
  simp only [Ind.readLevelM, Ind.getStore, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun
  cases hd : (IndCtx.store s).decodeL h with
  | none =>
    simp only [hd, Ind.fail, throw, throwThe, MonadExceptOf.throw] at hrun
    cases hrun
  | some v =>
    simp only [hd] at hrun
    cases hrun
    exact ⟨rfl, rfl⟩

/-- con-ron `readLevelM_pstep`: `readLevelM` at the pure grade's
frame.  The model's read-back moves nothing, so the step is `PStep.refl`. -/
private theorem readLevelM_pstep_br' {s s' : σ} {h : Handle} {u : Level}
    (hok : StateOK s) (hrun : Ind.readLevelM h s = .ok (u, s')) : PStep s s' := by
  obtain ⟨rfl, -⟩ := readLevelM_run_br' hrun
  exact PStep.refl hok

private theorem readLevelM_denote_L_br' {s s' : σ} {h : Handle} {u : Level}
    (hrun : Ind.readLevelM h s = .ok (u, s')) :
    Store.decodeL (IndCtx.store s) h = some u :=
  (readLevelM_run_br' hrun).2

/-- copy of `mapM_option_cons_inv`: `Option`'s `mapM` at a cons, inverted. -/
private theorem mapM_option_cons_inv_br' {α β : Type} {f : α → Option β} {x : α} {xs : List α}
    {ys : List β} (h : (x :: xs).mapM f = some ys) :
    ∃ y ys', ys = y :: ys' ∧ f x = some y ∧ xs.mapM f = some ys' := by
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
  cases hx : f x with
  | none => rw [hx] at h; simp at h
  | some y =>
    rw [hx] at h
    cases hxs : xs.mapM f with
    | none => rw [hxs] at h; simp at h
    | some zs =>
      rw [hxs] at h
      simp only [Option.bind_some, Option.some.injEq] at h
      exact ⟨y, zs, h.symm, rfl, rfl⟩

/-- copy of `dMember_inv`: a denoted member, field by field. -/
private theorem dMember_inv_br' {st : Store} {m : Ind.MemberShape} {mP : ConLeche.MemberShape}
    (h : dMember st m = some mP) :
    Store.decCV st m.cvT = some mP.cvT ∧ m.nIdx = mP.nIdx ∧
      dCtors st m.ctors = some mP.ctors ∧
      Store.decCV st m.declared = some mP.declared := by
  simp only [dMember] at h
  cases h1 : Store.decCV st m.cvT with
  | none => rw [h1] at h; exact nomatch h
  | some cv =>
  cases h3 : Store.decCV st m.declared with
  | none => rw [h1, h3] at h; exact nomatch h
  | some dv =>
  cases h2 : dCtors st m.ctors with
  | none => rw [h1, h3, h2] at h; exact nomatch h
  | some cs =>
  rw [h1, h3, h2] at h
  obtain rfl := (Option.some.inj h).symm
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- copy of `dShape_inv`: a denoted shape, field by field. -/
private theorem dShape_inv_br' {st : Store} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    (h : dShape st p = some pP) :
    p.members.mapM (dMember st) = some pP.members ∧ p.recs.mapM (dRec st) = some pP.recs ∧
      p.nP = pP.nP ∧ Store.decodeN st p.elim = some pP.elim ∧
      Store.decodeL st p.resSort = some pP.resSort ∧ p.large = pP.large ∧
      p.isProp = pP.isProp := by
  simp only [dShape] at h
  cases h1 : p.members.mapM (dMember st) with
  | none => rw [h1] at h; exact nomatch h
  | some ms =>
  cases h2 : p.recs.mapM (dRec st) with
  | none => rw [h1, h2] at h; exact nomatch h
  | some rs =>
  cases h3 : Store.decodeN st p.elim with
  | none => rw [h1, h2, h3] at h; exact nomatch h
  | some el =>
  cases h4 : Store.decodeL st p.resSort with
  | none => rw [h1, h2, h3, h4] at h; exact nomatch h
  | some so =>
  rw [h1, h2, h3, h4] at h
  obtain rfl := (Option.some.inj h).symm
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- copy of `numCtorsOf_spec`. -/
private theorem numCtorsOf_spec_br' {st : Store} :
    ∀ {ms : List Ind.MemberShape} {msP : List ConLeche.MemberShape},
      ms.mapM (dMember st) = some msP → Ind.numCtorsOf ms = ConLeche.numCtorsOf msP := by
  intro ms
  induction ms with
  | nil =>
    intro msP h
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | cons m ms ih =>
    intro msP h
    obtain ⟨mP, msP', rfl, hm, hms⟩ := mapM_option_cons_inv_br' h
    obtain ⟨-, -, hcs, -⟩ := dMember_inv_br' hm
    simp only [Ind.numCtorsOf, ConLeche.numCtorsOf, ih hms,
      ConLeche.option_mapM_length (f := dCtor st) hcs]

/-- copy of `BlockShape.k_spec`. -/
private theorem BlockShape.k_spec_br' {st : Store} {p : Ind.BlockShape}
    {pP : ConLeche.BlockShape} (h : dShape st p = some pP) : p.k = pP.k := by
  obtain ⟨hms, -, -, -, -, -, -⟩ := dShape_inv_br' h
  simp only [Ind.BlockShape.k, ConLeche.BlockShape.k, ConLeche.option_mapM_length hms]

/-- copy of `BlockShape.numCtors_spec`. -/
private theorem BlockShape.numCtors_spec_br' {st : Store} {p : Ind.BlockShape}
    {pP : ConLeche.BlockShape} (h : dShape st p = some pP) :
    p.numCtors = pP.numCtors := by
  obtain ⟨hms, -, -, -, -, -, -⟩ := dShape_inv_br' h
  exact numCtorsOf_spec_br' hms

theorem blockLargeElimAllowed_spec (p : Ind.BlockShape) (pP : ConLeche.BlockShape)
    (nested : Bool) :
    PSpecL σ (fun st => dShape st p = some pP) (Ind.blockLargeElimAllowed p nested)
      (RV (ConLeche.blockLargeElimAllowed pP nested)) := by
  intro s₀ s' r hok hp hrun
  have hk := BlockShape.k_spec_br' hp
  have hn := BlockShape.numCtors_spec_br' hp
  simp only [Ind.blockLargeElimAllowed] at hrun
  obtain ⟨l, s₁, h1, h2⟩ := AM.bind_ok hrun
  have p1 := readLevelM_pstep_br' hok h1
  have hl := readLevelM_denote_L_br' h1
  obtain ⟨-, -, -, -, hs, hlg, -⟩ := dShape_inv_br' hp
  have hres : pP.resSort = l := by
    rw [hl] at hs; exact (Option.some.inj hs).symm
  replace hlg := hlg.symm
  simp only [RV, ConLeche.blockLargeElimAllowed, hres, hlg, ← hk, ← hn]
  by_cases hz : Level.isNeverZero l = true
  · rw [ite_eq_left hz] at h2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    exact ⟨p1, by simp [hz]⟩
  · rw [ite_eq_right hz] at h2
    simp only [Bool.not_eq_true] at hz
    cases nested
    · obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨p1, by simp [hz]⟩
    · obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨p1, by simp [hz]⟩

theorem blockLargeElimAllowed_cspec {env : Env} (fe : EnvV)
    (p : Ind.BlockShape) (pP : ConLeche.BlockShape) (nested : Bool) :
    CSpec σ Pf env fe (fun st => dShape st p = some pP) (Ind.blockLargeElimAllowed p nested)
      (RV (ConLeche.blockLargeElimAllowed pP nested)) := by
  intro s₀ s' r hok hp hrun
  obtain ⟨hstep, hr⟩ :=
    blockLargeElimAllowed_spec p pP nested s₀ s' r hok.state hp hrun
  exact ⟨hstep.toCore hok, hr⟩

end ConLecheX86.Link.Ind
