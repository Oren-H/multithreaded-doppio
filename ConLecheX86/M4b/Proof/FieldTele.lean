-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module
public import ConLecheX86.M4b.Proof.Run
public import ConLeche.Cached.ExprOpsC
public import ConLeche.Verify.Cached.IndWalksC
public import ConLeche.Verify.Cached.OpsC
public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Proof.Compat
public import ConLecheX86.M3a.Inst1Link
public import ConLecheX86.M3a.AbstractLink

@[expose] public section

namespace ConLecheX86.Link.Ind

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ] [IndLaw σ] {Pf : Env}

theorem failDanglingE_ok' {α : Type} {r : α} {s s' : σ}
    (h : (failDanglingE : AM σ α) s = .ok (r, s')) : False :=
  AM.fail_ok h

omit [IndLaw σ] in
theorem getStore_run' {s s' : σ} {st : Store}
    (h : (getStore : AM σ Store) s = .ok (st, s')) : st = IndCtx.store s ∧ s' = s := by
  have e : (getStore : AM σ Store) s = .ok (IndCtx.store s, s) := rfl
  rw [e] at h
  have he := Except.ok.inj h
  exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

theorem tagOf_run' {s s' : σ} {h : Handle} {t : ETag}
    (hrun : tagOf h s = .ok (t, s')) :
    s' = s ∧ (t = ETag.forallE ↔ ∃ ty b, (IndCtx.store s).viewE? h = some (.forallE ty b)) := by
  unfold tagOf at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := getStore_run' h1
  cases hv : (IndCtx.store s₁).viewE? h with
  | none => rw [hv] at h2; exact absurd h2 (fun hc => failDanglingE_ok' hc)
  | some v =>
    rw [hv] at h2
    cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; simp)

theorem viewBind_run' {s s' : σ} {h : Handle} {r : Option (Handle × Handle)}
    (hrun : viewBind h s = .ok (r, s')) :
    s' = s ∧ ∀ ty b, (IndCtx.store s).viewE? h = some (.forallE ty b) → r = some (ty, b) := by
  unfold viewBind at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := getStore_run' h1
  cases hv : (IndCtx.store s₁).viewE? h with
  | none =>
    rw [hv] at h2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
    exact ⟨rfl, fun _ _ hh => nomatch hh⟩
  | some v =>
    rw [hv] at h2
    cases v <;> (obtain ⟨rfl, rfl⟩ := AM.pure_ok h2; refine ⟨rfl, ?_⟩; intro ty b hh; simp_all)

theorem denote_forallE_inv' {st : Store} (hwf : st.WF) {h ty b : Handle} {hP : Expr}
    (hv : st.viewE? h = some (.forallE ty b)) (hd : st.decodeE h = some hP) :
    ∃ dP bP, hP = .forallE dP bP ∧ st.decodeE ty = some dP ∧ st.decodeE b = some bP := by
  rw [decodeE_of_view hwf hv] at hd
  obtain ⟨x, y, hx, hy, hxy⟩ := opt2_eq_some.mp hd
  exact ⟨x, y, hxy.symm, hx, hy⟩

theorem denoteEList_ext'_ft {st st' : Store} (hx : Store.Ext st st') :
    ∀ {bs : List Handle} {xs : List Expr}, denoteEList st bs = some xs →
      denoteEList st' bs = some xs
  | [], _, h => h
  | b :: bs, xs, h => by
    simp only [denoteEList] at h ⊢
    cases hb : st.decodeE b with
    | none => rw [hb] at h; simp at h
    | some x =>
      cases hr : denoteEList st bs with
      | none => rw [hb, hr] at h; simp at h
      | some ys =>
        rw [hb, hr] at h
        rw [decodeE_ext hx hb, denoteEList_ext'_ft hx hr]
        exact h

theorem PStep.of_grows' {s : σ} {st' : Store} (hok : StateOK s) (hwf' : st'.WF)
    (hg : Kept.Grows (IndCtx.store s) st') : PStep s (IndCtx.setStore s st') := by
  have e := (hI (σ := σ)).store_set s st'
  refine ⟨⟨?_, ?_⟩, ?_, fun P env V hk => (hI (σ := σ)).grow hk hg hwf'⟩
  · rw [e]; exact hwf'
  · rw [e]; exact hg.ext.ctx.trans hok.ctx
  · rw [e]; exact hg.ext

theorem runStoreW_run' {α : Type} {f : Store → Option (α × Store)} {s s' : σ} {a : α}
    (hrun : (runStoreW f : AM σ α) s = .ok (a, s')) :
    ∃ st', f (IndCtx.store s) = some (a, st') ∧ s' = IndCtx.setStore s st' := by
  unfold runStoreW at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := getStore_run' h1
  cases hf : f (IndCtx.store s₁) with
  | none => rw [hf] at h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨a', st'⟩ := p
    rw [hf] at h2
    obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok h2
    have e3 := AM.modify_ok h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    exact ⟨st', rfl, e3⟩

theorem intern_run' {v : Node} {s s' : σ} {h : Handle}
    (hrun : (intern v : AM σ Handle) s = .ok (h, s')) :
    ∃ st', (IndCtx.store s).intern v = some (h, st') ∧ s' = IndCtx.setStore s st' := by
  unfold intern at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := getStore_run' h1
  cases hf : (IndCtx.store s₁).intern v with
  | none => rw [hf] at h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨a', st'⟩ := p
    rw [hf] at h2
    obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok h2
    have e3 := AM.modify_ok h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    exact ⟨st', rfl, e3⟩

theorem abstractRangeFast_run' {fuel : Nat} {s s' : σ} {e r : Handle} {E : Expr} {d k c : Nat}
    (hok : StateOK s) (he : Store.decodeE (IndCtx.store s) e = some E)
    (hrun : abstractRangeFast fuel e d k c s = .ok (r, s')) :
    PStep s s' ∧ Store.decodeE (IndCtx.store s') r = some (E.abstractRange d k c) := by
  unfold abstractRangeFast at hrun
  obtain ⟨st', hf, rfl⟩ := runStoreW_run' hrun
  obtain ⟨hwf', hg, hr⟩ := absRangeW_spec hok.ctx hok.wf he hf
  refine ⟨PStep.of_grows' hok hwf' hg, ?_⟩
  rw [(hI (σ := σ)).store_set]; exact hr

theorem instantiate1Fast_run' {fuel : Nat} {s s' : σ} {e v r : Handle} {E V : Expr} {d : Nat}
    (hok : StateOK s) (he : Store.decodeE (IndCtx.store s) e = some E)
    (hv : Store.decodeE (IndCtx.store s) v = some V)
    (hrun : instantiate1Fast fuel e v d s = .ok (r, s')) :
    PStep s s' ∧ Store.decodeE (IndCtx.store s') r = some (E.instantiate1 V d) := by
  unfold instantiate1Fast at hrun
  obtain ⟨st', hf, rfl⟩ := runStoreW_run' hrun
  obtain ⟨hwf', hg, hr⟩ := inst1W_spec hok.wf he hv hf
  refine ⟨PStep.of_grows' hok hwf' hg, ?_⟩
  rw [(hI (σ := σ)).store_set]; exact hr

theorem internForallEE_run' {s s' : σ} {ty b : Handle} {tyP bP : Expr} {h : Handle}
    (hok : StateOK s)
    (hty : Store.decodeE (IndCtx.store s) ty = some tyP)
    (hb : Store.decodeE (IndCtx.store s) b = some bP)
    (hrun : internForallEE ty b s = .ok (h, s')) :
    PStep s s' ∧ Store.decodeE (IndCtx.store s') h = some (.forallE tyP bP) := by
  unfold internForallEE internE at hrun
  obtain ⟨st', hi, rfl⟩ := intern_run' hrun
  obtain ⟨hwf', hg, hd⟩ := grows_mkForallE hok.wf hty hb hi
  refine ⟨PStep.of_grows' hok hwf' hg, ?_⟩
  rw [(hI (σ := σ)).store_set]; exact hd

/-! ## The telescope readers -/

theorem piBinders_run : ∀ (fuel : Nat) {h : Handle} {hP : Expr} {s₀ s' : σ}
    {r : List Handle × Handle},
    StateOK s₀ → Store.decodeE (IndCtx.store s₀) h = some hP →
    Ind.piBinders fuel h s₀ = .ok (r, s') →
    s' = s₀ ∧ denoteEList (IndCtx.store s₀) r.1 = some hP.piBinders.1 ∧
      Store.decodeE (IndCtx.store s₀) r.2 = some hP.piBinders.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro h hP s₀ s' r _ _ hrun
    simp only [Ind.piBinders] at hrun
    exact absurd hrun (fun hc => AM.fail_ok hc)
  | succ n ih =>
    intro h hP s₀ s' r hok hd hrun
    simp only [Ind.piBinders] at hrun
    obtain ⟨t, s₁, h0, h1⟩ := AM.bind_ok hrun
    obtain ⟨hs1, htag⟩ := tagOf_run' h0
    subst hs1
    by_cases htg : (t == ETag.forallE) = true
    · rw [ite_eq_left htg] at h1
      obtain ⟨ty, b, hv⟩ := htag.mp (by simpa using htg)
      obtain ⟨o, s₂, h2, h3⟩ := AM.bind_ok h1
      obtain ⟨hs2, ho⟩ := viewBind_run' h2
      subst hs2
      rw [ho ty b hv] at h3
      obtain ⟨dP, bP, rfl, hdd, hbd⟩ := denote_forallE_inv' hok.wf hv hd
      dsimp only at h3
      obtain ⟨q, s₃, h4, h5⟩ := AM.bind_ok h3
      obtain ⟨rfl, hq1, hq2⟩ := ih hok hbd h4
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h5
      refine ⟨rfl, ?_, hq2⟩
      simp [denoteEList, hdd, hq1, Expr.piBinders]
    · rw [ite_eq_right htg] at h1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h1
      refine ⟨rfl, ?_⟩
      cases hP with
      | forallE d b =>
        obtain ⟨ty, b', hv, -⟩ := decodeE_forallE_inv hd
        exact absurd (by simpa using htag.mpr ⟨ty, b', hv⟩) htg
      | _ => exact ⟨rfl, hd⟩

theorem piBinders_spec (fuel : Nat) (h : Handle) (hP : Expr) :
    PSpec σ (fun st => Store.decodeE st h = some hP)
      (Ind.piBinders fuel h)
      (fun st r => denoteEList st r.1 = some (Expr.piBinders hP).1 ∧
        Store.decodeE st r.2 = some (Expr.piBinders hP).2) := by
  intro s₀ s' r hok hd hrun
  obtain ⟨rfl, h1, h2⟩ := piBinders_run fuel hok hd hrun
  exact ⟨PStep.refl hok, h1, h2⟩

theorem closeTelescopeGo_spec (i : Nat) (bs : List Handle) :
    ∀ (k : Nat) (bsP : List Expr) (body : Handle) (bodyP : Expr),
    PSpec σ (fun st => denoteEList st bs = some bsP ∧
        Store.decodeE st body = some bodyP)
      (Ind.closeTelescopeGo i k bs body)
      (RE (Expr.closeTelescopeGoC i k bsP bodyP)) := by
  induction bs with
  | nil =>
    intro k bsP body bodyP s₀ s' r hok hpre hrun
    obtain ⟨hbs, hbody⟩ := hpre
    simp only [denoteEList, Option.some.injEq] at hbs
    subst hbs
    simp only [Ind.closeTelescopeGo] at hrun
    obtain ⟨p, hr⟩ := abstractRangeFast_run' hok hbody hrun
    refine ⟨p, ?_⟩
    show Store.decodeE _ r = _
    rw [hr, Expr.closeTelescopeGoC, Expr.abstractRangeC_spec]
  | cons dom bs ih =>
    intro k bsP body bodyP s₀ s' r hok hpre hrun
    obtain ⟨hbs, hbody⟩ := hpre
    simp only [denoteEList] at hbs
    cases hdom : Store.decodeE (IndCtx.store s₀) dom with
    | none => rw [hdom] at hbs; simp at hbs
    | some domP =>
    cases hrest : denoteEList (IndCtx.store s₀) bs with
    | none => rw [hdom, hrest] at hbs; simp at hbs
    | some rest =>
    rw [hdom, hrest] at hbs
    obtain rfl := (Option.some.inj hbs).symm
    simp only [Ind.closeTelescopeGo] at hrun
    obtain ⟨d', s1, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨p1, hd'⟩ := abstractRangeFast_run' hok hdom k1
    obtain ⟨inner, s2, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hin⟩ := ih (k + 1) rest body bodyP s1 s2 inner p1.ok
      ⟨denoteEList_ext'_ft p1.ext hrest, decodeE_ext p1.ext hbody⟩ k2
    obtain ⟨p3, hr⟩ := internForallEE_run' p2.ok (decodeE_ext p2.ext hd') hin z2
    refine ⟨p1.trans (p2.trans p3), ?_⟩
    show Store.decodeE _ r = _
    rw [hr, Expr.closeTelescopeGoC, Expr.abstractRangeC_spec, Expr.mkForallE_eq]

theorem closeTelescope_spec (bs : List Handle)
    (bsP : List Expr) (i : Nat) (body : Handle) (bodyP : Expr) :
    PSpec σ (fun st => denoteEList st bs = some bsP ∧
        Store.decodeE st body = some bodyP)
      (Ind.closeTelescope bs i body)
      (RE (ConLeche.closeTelescope bsP i bodyP)) := by
  rw [← Expr.closeTelescopeC_eq]
  exact closeTelescopeGo_spec i bs 0 bsP body bodyP

theorem instPisWith_spec : ∀ (args : List Handle) (argsP : List Expr) (e : Handle) (eP : Expr),
    PSpec σ (fun st => denoteEList st args = some argsP ∧
        Store.decodeE st e = some eP)
      (Ind.instPisWith args e)
      (ROp RE (ConLeche.instPisWith argsP eP)) := by
  intro args
  induction args with
  | nil =>
    intro argsP e eP s₀ s' r hok hp hrun
    obtain ⟨ha, hd⟩ := hp
    simp only [denoteEList, Option.some.injEq] at ha
    subst ha
    simp only [Ind.instPisWith] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, _, rfl, hd⟩
  | cons a args ih =>
    intro argsP e eP s₀ s' r hok hp hrun
    obtain ⟨ha, hd⟩ := hp
    simp only [denoteEList] at ha
    cases hA : Store.decodeE (IndCtx.store s₀) a with
    | none => rw [hA] at ha; simp at ha
    | some aP =>
    cases hR : denoteEList (IndCtx.store s₀) args with
    | none => rw [hA, hR] at ha; simp at ha
    | some restP =>
    rw [hA, hR] at ha
    obtain rfl := (Option.some.inj ha).symm
    simp only [Ind.instPisWith] at hrun
    obtain ⟨t, s₁, h0, h1⟩ := AM.bind_ok hrun
    obtain ⟨hs1, htag⟩ := tagOf_run' h0
    subst hs1
    by_cases htg : (t == ETag.forallE) = true
    · rw [ite_eq_left htg] at h1
      obtain ⟨ty, b, hv⟩ := htag.mp (by simpa using htg)
      obtain ⟨o, s₂, h2, h3⟩ := AM.bind_ok h1
      obtain ⟨hs2, ho⟩ := viewBind_run' h2
      subst hs2
      rw [ho ty b hv] at h3
      obtain ⟨dP, bP, rfl, hdd, hbd⟩ := denote_forallE_inv' hok.wf hv hd
      dsimp only at h3
      obtain ⟨b', s₃, h4, h5⟩ := AM.bind_ok h3
      obtain ⟨p2, hb'⟩ := instantiate1Fast_run' hok hbd hA h4
      obtain ⟨p3, hr⟩ := ih restP b' (bP.instantiate1 aP 0) s₃ s' r p2.ok
        ⟨denoteEList_ext'_ft p2.ext hR, hb'⟩ h5
      exact ⟨p2.trans p3, by simpa only [ConLeche.instPisWith] using hr⟩
    · rw [ite_eq_right htg] at h1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h1
      refine ⟨PStep.refl hok, ?_⟩
      show ConLeche.instPisWith (aP :: restP) eP = none
      cases eP with
      | forallE d b =>
        obtain ⟨ty, b', hv, -⟩ := decodeE_forallE_inv hd
        exact absurd (by simpa using htag.mpr ⟨ty, b', hv⟩) htg
      | _ => rfl

end ConLecheX86.Link.Ind
