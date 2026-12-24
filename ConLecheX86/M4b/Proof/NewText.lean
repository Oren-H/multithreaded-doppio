module

public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Proof.Compat
public import ConLecheX86.M3a.LevelInstLink

@[expose] public section

namespace ConLecheX86.Link.Ind

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Link

section NewText

variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-- `viewLs`, as a run: the state stands still and the node's view is the list. -/
theorem viewLs_run_nt {s s' : σ} {u : Handle} {v : List Handle}
    (hrun : (viewLs u : AM σ (List Handle)) s = .ok (v, s')) :
    s' = s ∧ (IndCtx.store s).viewLs? u = some v := by
  simp only [viewLs, failDanglingLs, fail, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.bind, Except.pure] at hrun
  cases hv : (IndCtx.store s).viewLs? u with
  | none => simp only [hv] at hrun; exact nomatch hrun
  | some w => simp only [hv, StateT.pure] at hrun; cases hrun; exact ⟨rfl, rfl⟩

/-- `runStoreW`, as a run: the store function's answer, and the state with its store replaced. -/
theorem runStoreW_run_nt {α : Type} {f : Store → Option (α × Store)} {s s' : σ} {a : α}
    (h : (runStoreW f : AM σ α) s = .ok (a, s')) :
    ∃ st', f (IndCtx.store s) = some (a, st') ∧ s' = IndCtx.setStore s st' := by
  unfold runStoreW at h
  obtain ⟨st, s1, h1, h2⟩ := AM.bind_ok h
  simp only [getStore, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure] at h1
  cases h1
  revert h2
  cases hf : f (IndCtx.store s) with
  | none => intro h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨a', st'⟩ := p
    intro h2
    obtain ⟨u, s2, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    simp only [setStore, set, MonadStateOf.set, StateT.set, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, pure, Except.pure] at h3
    cases h3
    exact ⟨st', rfl, rfl⟩

/-- **`instLPFast`**: a pure-grade step, and the result decodes
to con-leche's `instantiateLevelParams` of the decodes. -/
theorem instLPFast_run_nt {fuel : Nat} {ks : List Handle} {us e : Handle} {s s' : σ} {r : Handle}
    {KS : List Name} {US : List Level} {E : Expr} (hok : StateOK s)
    (hks : denoteNList (IndCtx.store s) ks = some KS)
    (hus : (IndCtx.store s).decodeLs us = some US) (he : (IndCtx.store s).decodeE e = some E)
    (hrun : (instLPFast fuel ks us e : AM σ Handle) s = .ok (r, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeE r = some (E.instantiateLevelParams KS US) := by
  unfold instLPFast at hrun
  obtain ⟨usL, s1, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨hs1, hv⟩ := viewLs_run_nt h1
  rw [hs1] at h2
  obtain ⟨st', hf, rfl⟩ := runStoreW_run_nt h2
  rw [denoteNList_eq_mapM] at hks
  obtain ⟨hwf', hg, hr⟩ := instLPW_spec_node hok.wf he (namesDec_of_mapM hks) hus hv hf
  have e' := (hI (σ := σ)).store_set s st'
  refine ⟨⟨⟨by rw [e']; exact hwf', by rw [e']; exact hg.ext.ctx.trans hok.ctx⟩, by rw [e']; exact hg.ext,
    fun P env V hk => (hI (σ := σ)).grow hk hg hwf'⟩, ?_⟩
  rw [e', hr, Expr.instLevelParams_spec]

/-- `instLPFast` at the core grade. -/
theorem instLPFast_cstep_nt {P env : Env} {fe : EnvV} {fuel : Nat} {ks : List Handle} {us e : Handle}
    {s s' : σ} {r : Handle} {KS : List Name} {US : List Level} {E : Expr} (hok : CheckOK P env fe s)
    (hks : denoteNList (IndCtx.store s) ks = some KS)
    (hus : (IndCtx.store s).decodeLs us = some US) (he : (IndCtx.store s).decodeE e = some E)
    (hrun : (instLPFast fuel ks us e : AM σ Handle) s = .ok (r, s')) :
    CoreStep P env fe s s' ∧ (IndCtx.store s').decodeE r = some (E.instantiateLevelParams KS US) := by
  obtain ⟨p, h⟩ := instLPFast_run_nt hok.state hks hus he hrun
  exact ⟨⟨⟨p.ok, p.kok P env fe hok.kok, hok.ext⟩, p.ext⟩, h⟩

/-- `lvlEq?` (the law's `isEquivL`), given the invariant at one view: a pure-grade step. -/
theorem lvlEq?_pstep_nt {P env : Env} {V : EnvV} {s s' : σ} {u v : Handle} {lu lv : Level}
    {r : Option Bool} (hk : KOK P env V s) (hu : (IndCtx.store s).decodeL u = some lu)
    (hv : (IndCtx.store s).decodeL v = some lv)
    (hrun : (lvlEq? u v : AM σ (Option Bool)) s = .ok (r, s')) :
    PStep s s' ∧ r = some (Level.isEquiv lu lv) := by
  obtain ⟨hk', hx, hr⟩ := (hI (σ := σ)).isEquivL hk hu hv hrun
  exact ⟨⟨⟨(hI (σ := σ)).wf hk', (hI (σ := σ)).ctx hk'⟩, hx, fun _ _ _ hk2 => ((hI (σ := σ)).isEquivL hk2 hu hv hrun).1⟩, hr⟩

/-- `lvlLeq?`, given the invariant at one view: a pure-grade step. -/
theorem lvlLeq?_pstep_nt {P env : Env} {V : EnvV} {s s' : σ} {u v : Handle} {lu lv : Level}
    {r : Option Bool} (hk : KOK P env V s) (hu : (IndCtx.store s).decodeL u = some lu)
    (hv : (IndCtx.store s).decodeL v = some lv)
    (hrun : (lvlLeq? u v : AM σ (Option Bool)) s = .ok (r, s')) :
    PStep s s' ∧ r = some (Level.leq lu lv) := by
  obtain ⟨hk', hx, hr⟩ := (hI (σ := σ)).leqL hk hu hv hrun
  exact ⟨⟨⟨(hI (σ := σ)).wf hk', (hI (σ := σ)).ctx hk'⟩, hx, fun _ _ _ hk2 => ((hI (σ := σ)).leqL hk2 hu hv hrun).1⟩, hr⟩

/-- `lvlLeq?` at the core grade. -/
theorem lvlLeq?_crun_nt {P env : Env} {fe : EnvV} {s s' : σ} {u v : Handle} {lu lv : Level}
    {r : Option Bool} (hok : CheckOK P env fe s) (hu : (IndCtx.store s).decodeL u = some lu)
    (hv : (IndCtx.store s).decodeL v = some lv)
    (hrun : (lvlLeq? u v : AM σ (Option Bool)) s = .ok (r, s')) :
    CoreStep P env fe s s' ∧ r = some (Level.leq lu lv) := by
  obtain ⟨p, h⟩ := lvlLeq?_pstep_nt hok.kok hu hv hrun
  exact ⟨⟨⟨p.ok, p.kok P env fe hok.kok, hok.ext⟩, p.ext⟩, h⟩

/-- A level-handle list's denotation at a cons. -/
theorem denoteLList_cons_inv_nt {st : Store} {u : Handle} {us : List Handle} {ls : List Level}
    (h : denoteLList st (u :: us) = some ls) :
    ∃ l ls', st.decodeL u = some l ∧ denoteLList st us = some ls' ∧ ls = l :: ls' := by
  simp only [denoteLList] at h
  split at h
  · rename_i x xs hx hxs
    simp only [Option.some.injEq] at h
    exact ⟨x, xs, hx, hxs, h.symm⟩
  · exact nomatch h

/-- A level-handle list's denotation survives store growth. -/
theorem denoteLList_ext_nt {st st' : Store} (hx : st.Ext st') :
    ∀ {l : List Handle} {ls : List Level}, denoteLList st l = some ls → denoteLList st' l = some ls
  | [], ls, h => h
  | u :: us, ls, h => by
    obtain ⟨x, xs, hu, hus, rfl⟩ := denoteLList_cons_inv_nt h
    simp only [denoteLList, decodeL_ext hx hu, denoteLList_ext_nt hx hus]

/-- `lvlsEqH?` (pointwise `lvlEq?`), given the invariant at one view: a pure-grade step, the invariant
kept there, and con-leche's `Level.isEquivList` of the decodes. -/
theorem lvlsEqH?_pstep_nt {P env : Env} {V : EnvV} :
    ∀ (us vs : List Handle) {lus lvs : List Level} {s s' : σ} {r : Option Bool},
      KOK P env V s → denoteLList (IndCtx.store s) us = some lus →
      denoteLList (IndCtx.store s) vs = some lvs →
      (lvlsEqH? us vs : AM σ (Option Bool)) s = .ok (r, s') →
      PStep s s' ∧ KOK P env V s' ∧ r = some (Level.isEquivList lus lvs)
  | [], [], lus, lvs, s, s', r, hk, hu, hv, hrun => by
    simp only [denoteLList, Option.some.injEq] at hu hv
    subst hu; subst hv
    simp only [lvlsEqH?] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl ⟨(hI (σ := σ)).wf hk, (hI (σ := σ)).ctx hk⟩, hk, rfl⟩
  | [], v :: vs, lus, lvs, s, s', r, hk, hu, hv, hrun => by
    simp only [denoteLList, Option.some.injEq] at hu
    subst hu
    obtain ⟨l, ls', -, -, rfl⟩ := denoteLList_cons_inv_nt hv
    simp only [lvlsEqH?] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl ⟨(hI (σ := σ)).wf hk, (hI (σ := σ)).ctx hk⟩, hk, rfl⟩
  | u :: us, [], lus, lvs, s, s', r, hk, hu, hv, hrun => by
    simp only [denoteLList, Option.some.injEq] at hv
    subst hv
    obtain ⟨l, ls', -, -, rfl⟩ := denoteLList_cons_inv_nt hu
    simp only [lvlsEqH?] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl ⟨(hI (σ := σ)).wf hk, (hI (σ := σ)).ctx hk⟩, hk, rfl⟩
  | u :: us, v :: vs, lus, lvs, s, s', r, hk, hu, hv, hrun => by
    obtain ⟨lu, lus', hlu, hlus, rfl⟩ := denoteLList_cons_inv_nt hu
    obtain ⟨lv, lvs', hlv, hlvs, rfl⟩ := denoteLList_cons_inv_nt hv
    simp only [lvlsEqH?] at hrun
    obtain ⟨b, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, hb⟩ := lvlEq?_pstep_nt hk hlu hlv h1
    have hk1 := p1.kok P env V hk
    subst hb
    simp only [Level.isEquivList]
    cases hq : Level.isEquiv lu lv with
    | false =>
      rw [hq] at h2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
      exact ⟨p1, hk1, rfl⟩
    | true =>
      rw [hq] at h2
      have hus1 : denoteLList (IndCtx.store s₁) us = some lus' := denoteLList_ext_nt p1.ext hlus
      have hvs1 : denoteLList (IndCtx.store s₁) vs = some lvs' := denoteLList_ext_nt p1.ext hlvs
      obtain ⟨p2, hk2, hr⟩ := lvlsEqH?_pstep_nt us vs hk1 hus1 hvs1 h2
      exact ⟨p1.trans p2, hk2, by simpa using hr⟩

/-- M1's `decodeLList` is Compat's `denoteLList`. -/
theorem denoteLList_of_decodeLList_nt {st : Store} :
    ∀ {l : List Handle} {ls : List Level}, st.decodeLList l = some ls → denoteLList st l = some ls
  | [], ls, h => by simpa [Store.decodeLList, denoteLList] using h
  | u :: us, ls, h => by
    simp only [Store.decodeLList] at h
    obtain ⟨x, xs, hx, hxs, rfl⟩ := opt2_eq_some.1 h
    simp only [denoteLList, hx, denoteLList_of_decodeLList_nt hxs]

theorem lvlsEq?_pstep_nt {P env : Env} {V : EnvV} {s s' : σ} {us vs : Handle}
    {usP vsP : List Level} {r : Option Bool} (hk : KOK P env V s)
    (hu : (IndCtx.store s).decodeLs us = some usP) (hv : (IndCtx.store s).decodeLs vs = some vsP)
    (hrun : (lvlsEq? us vs : AM σ (Option Bool)) s = .ok (r, s')) :
    PStep s s' ∧ KOK P env V s' ∧ r = some (Level.isEquivList usP vsP) := by
  unfold lvlsEq? at hrun
  obtain ⟨a, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨hs1, ha⟩ := viewLs_run_nt k1
  rw [hs1] at z1
  obtain ⟨b, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨hs2, hb⟩ := viewLs_run_nt k2
  rw [hs2] at z2
  obtain ⟨hs, hv', -, hl⟩ := decodeLs_inv hu
  obtain ⟨hs', hv'', -, hl'⟩ := decodeLs_inv hv
  rw [ha] at hv'; cases hv'
  rw [hb] at hv''; cases hv''
  exact lvlsEqH?_pstep_nt _ _ hk (denoteLList_of_decodeLList_nt hl) (denoteLList_of_decodeLList_nt hl') z2

theorem lvlsEq?_crun_nt {P env : Env} {fe : EnvV} {s₀ s' : σ}
    {us vs : Handle} {usP vsP : List Level} {r : Option Bool}
    (hok : CheckOK P env fe s₀) (hu : Store.decodeLs (IndCtx.store s₀) us = some usP)
    (hv : Store.decodeLs (IndCtx.store s₀) vs = some vsP)
    (hrun : Ind.lvlsEq? us vs s₀ = .ok (r, s')) :
    CoreStep P env fe s₀ s' ∧ r = some (Level.isEquivList usP vsP) := by
  obtain ⟨p, hk', h⟩ := lvlsEq?_pstep_nt hok.kok hu hv hrun
  exact ⟨⟨⟨p.ok, hk', hok.ext⟩, p.ext⟩, h⟩

/-- `lvlEq?` at the core grade. -/
theorem lvlEq?_crun_nt {P env : Env} {fe : EnvV} {s s' : σ} {u v : Handle} {lu lv : Level}
    {r : Option Bool} (hok : CheckOK P env fe s) (hu : (IndCtx.store s).decodeL u = some lu)
    (hv : (IndCtx.store s).decodeL v = some lv)
    (hrun : (lvlEq? u v : AM σ (Option Bool)) s = .ok (r, s')) :
    CoreStep P env fe s s' ∧ r = some (Level.isEquiv lu lv) := by
  obtain ⟨p, h⟩ := lvlEq?_pstep_nt hok.kok hu hv hrun
  exact ⟨⟨⟨p.ok, p.kok P env fe hok.kok, hok.ext⟩, p.ext⟩, h⟩

end NewText

end ConLecheX86.Link.Ind
