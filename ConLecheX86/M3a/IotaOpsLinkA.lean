module

public import ConLecheX86.M3a.IotaOps
public import ConLecheX86.M3a.IotaLinkBase
public import ConLecheX86.M3k.Grow
public import ConLecheX86.M3a.LevelInstLink
public import ConLecheX86.M3a.SpineRevLink

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

variable {P env : Env} {fe : EnvV}

/-- M1's list decode of level handles is M4a's `decLs` (as `SharedL.decodeLList_eq_decLs`, which
this file cannot import: `SharedLink` imports this file). -/
theorem iops_decodeLList_eq_decLs {st : Store} :
    ∀ (hs : List Handle), st.decodeLList hs = st.decLs hs
  | [] => rfl
  | u :: us => by
    have ih := iops_decodeLList_eq_decLs (st := st) us
    simp only [Store.decodeLList, Store.decLs, List.mapM_cons] at ih ⊢
    rw [ih]
    cases st.decodeL u <;> cases us.mapM st.decodeL <;> rfl

/-- M3a's list decode of expression handles is M4a's `decEs`. -/
theorem decodeEList_eq_decEs {st : Store} : ∀ (hs : List Handle), st.decodeEList hs = st.decEs hs
  | [] => rfl
  | u :: us => by
    have ih := decodeEList_eq_decEs (st := st) us
    simp only [Store.decodeEList, Store.decEs, List.mapM_cons] at ih ⊢
    rw [ih]
    cases st.decodeE u <;> cases us.mapM st.decodeE <;> rfl

theorem iops_runW_ok {α : Type} {f : Store → Option (α × Store)} {s s' : RState} {a : α} :
    Red.runW f s = .ok (a, s') ↔ ∃ st', f s.store = some (a, st') ∧ s' = { s with store := st' } := by
  unfold Red.runW
  cases hf : f s.store with
  | none => simp [hf, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
      Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, set, StateT.set,
      MonadStateOf.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  | some p =>
    obtain ⟨b, st'⟩ := p
    simp [hf, eq_comm, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
      Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, set, StateT.set,
      MonadStateOf.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
    exact ⟨fun ⟨h1, h2⟩ => ⟨st', ⟨h1, rfl⟩, h2⟩, fun ⟨_, ⟨h1, h3⟩, h2⟩ => ⟨h1, h3 ▸ h2⟩⟩

/-- **A store function that grows the store**, run in the monad (`RunsA`). -/
theorem iops_runW_runs {α : Type} {s₀ : RState} {f : Store → Option (α × Store)}
    {Q : Store → α → Prop} (hs : KOKL P env fe s₀)
    (hf : ∀ a st', f s₀.store = some (a, st') → st'.WF ∧ Kept.Grows s₀.store st' ∧ Q st' a) :
    RunsA P env fe s₀ (Red.runW f) Q := by
  intro r s' hr
  obtain ⟨st', hi, rfl⟩ := iops_runW_ok.mp hr
  obtain ⟨hwf', hg, hq⟩ := hf r st' hi
  exact ⟨hs.grow hwf' hg, hg.ext, hq⟩

theorem Red.instLPH_runsA {s₀ : RState} {ks us : List Handle} {e : Handle} {KS : List Name}
    {US : List Level} {E : Expr} (hs : KOKL P env fe s₀) (hks : s₀.store.decNs ks = some KS)
    (hus : s₀.store.decLs us = some US) (he : s₀.store.decodeE e = some E) :
    RunsA P env fe s₀ (Red.instLPH ks us e)
      (fun st h => st.decodeE h = some (E.instantiateLevelParams KS US)) :=
  iops_runW_runs hs (fun _ _ hrun =>
    instLPW_spec' hs.wf he (namesDec_of_mapM hks)
      (by rw [iops_decodeLList_eq_decLs]; exact hus) hrun)

theorem Red.substLsH_runsA {s₀ : RState} {ks us ls : List Handle} {KS : List Name}
    {US LS : List Level} (hs : KOKL P env fe s₀) (hks : s₀.store.decNs ks = some KS)
    (hus : s₀.store.decLs us = some US) (hls : s₀.store.decLs ls = some LS) :
    RunsA P env fe s₀ (Red.substLsH ks us ls)
      (fun st hs => st.decLs hs = some (LS.map (Level.subst KS US))) :=
  iops_runW_runs hs (fun hs' st' hrun => by
    obtain ⟨h1, h2, h3⟩ := substLsW_spec ls LS s₀.store hs' st' hs.wf (namesDec_of_mapM hks)
      (by rw [iops_decodeLList_eq_decLs]; exact hus)
      (by rw [iops_decodeLList_eq_decLs]; exact hls) hrun
    exact ⟨h1, h2, by rw [← iops_decodeLList_eq_decLs]; exact h3⟩)

theorem Red.instSpineH_runsA {s₀ : RState} {args : List Handle} {t : Nat} {e : Handle}
    {argsE : List Expr} {E : Expr} (hs : KOKL P env fe s₀)
    (ha : s₀.store.decEs args = some argsE) (he : s₀.store.decodeE e = some E) :
    RunsA P env fe s₀ (Red.instSpineH args t e)
      (fun st h => st.decodeE h = some (Expr.instSpineC argsE t E)) :=
  iops_runW_runs hs (fun _ _ hrun =>
    instSpineW_spec' hs.wf he (by rw [decodeEList_eq_decEs]; exact ha) hrun)

theorem Red.piResidualH_runsA {s₀ : RState} {e : Handle} {args : List Handle} {E : Expr}
    {argsE : List Expr} (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E)
    (ha : s₀.store.decEs args = some argsE) :
    RunsA P env fe s₀ (Red.piResidualH e args)
      (fun st o => OptRel (fun r R => st.decodeE r = some R) o (Expr.piResidual E argsE)) :=
  iops_runW_runs hs (fun _ _ hrun =>
    piResidualW_spec' hs.wf he (by rw [decodeEList_eq_decEs]; exact ha) hrun)

end ConLecheX86.Link
