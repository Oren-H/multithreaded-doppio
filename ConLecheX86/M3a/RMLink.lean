module

public import ConLecheX86.M3b.Runs
public import ConLecheX86.M3a.RMLevel
public import ConLecheX86.M3a.RedLink
public import ConLecheX86.M3a.LevelInstLink
public import ConLecheX86.M3a.AbstractLink
public import ConLecheX86.M3a.LiftLink
public import ConLecheX86.M3a.InstListLink
public import ConLecheX86.M3k.Levels
public import ConLecheX86.M3k.LevelsKeep

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model Std.WP

/-! ## Lists of handles: the `map` form of the fields and the `mapM` form of the decodes -/

namespace RML

theorem map_of_mapM {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {L : List β}, l.mapM f = some L → l.map f = L.map some
  | [], L, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; rfl
  | a :: l, L, h => by
    simp only [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some L' =>
        simp only [ha, hl, bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        simp only [List.map_cons, ha, map_of_mapM hl]

theorem mapM_of_map {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {L : List β}, l.map f = L.map some → l.mapM f = some L
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l, b :: L, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.mapM_cons, h.1, mapM_of_map h.2, bind, Option.bind, pure]

theorem map_decodeE_ext {st st' : Store} (hx : Store.Ext st st') {l : List Handle}
    {L : List Expr} (h : l.map st.decodeE = L.map some) : l.map st'.decodeE = L.map some :=
  map_of_mapM (EnvGrow.mapM_some_mono (fun _ _ hd => decodeE_ext hx hd) (mapM_of_map h))

theorem length_of_map {α β : Type} {f : α → Option β} {l : List α} {L : List β}
    (h : l.map f = L.map some) : l.length = L.length := by
  have := congrArg List.length h
  simpa using this

theorem getElem_of_map {α β : Type} {f : α → Option β} {l : List α} {L : List β}
    (h : l.map f = L.map some) (i : Nat) (h₁ : i < l.length) (h₂ : i < L.length) :
    f l[i] = some L[i] := by
  have := congrArg (·[i]?) h
  simpa [List.getElem?_map, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂] using this

/-- The `map` form of an array of handles gives `ArgsDec` (the bulk walks' hypothesis). -/
theorem argsDec_of_map {st : Store} {vs : Array Handle} {Vs : List Expr}
    (h : vs.toList.map st.decodeE = Vs.map some) : ArgsDec st vs Vs.toArray := by
  have hl := length_of_map h
  refine ⟨by simpa using hl, fun i h₁ h₂ => ?_⟩
  have := getElem_of_map h i (by simpa using h₁) (by simpa using h₂)
  simpa using this

/-- The `map` form of a list of handles gives `ValsDec` (`instantiateLift`'s hypothesis). -/
theorem valsDec_of_map {st : Store} {vs : List Handle} {Vs : List Expr}
    (h : vs.map st.decodeE = Vs.map some) : ValsDec st vs.toArray Vs := by
  have hl := length_of_map h
  refine ⟨by simpa using hl, fun i h₁ h₂ => ?_⟩
  have := getElem_of_map h i (by simpa using h₁) h₂
  simpa using this

end RML

variable {P env : Env} {fe : EnvV}

/-! ## The two run shapes of the wrappers -/

theorem Red.runW_grows_runs {α : Type} {s₀ : RState} {f : Store → Option (α × Store)}
    {Q : Store → α → Prop} (hs : KOKL P env fe s₀)
    (hf : ∀ a st', f s₀.store = some (a, st') → st'.WF ∧ Kept.Grows s₀.store st' ∧ Q st' a) :
    Runs P env fe s₀ (Red.runW f) Q := by
  intro r s' hr
  obtain ⟨st', hi, rfl⟩ := Red.runW_ok.mp hr
  obtain ⟨hwf', hg, hq⟩ := hf r st' hi
  exact ⟨hs.grow hwf' hg, hg.ext, hq⟩

/-- **A read of the store**: the state is unchanged. -/
theorem Red.readS_runs {α : Type} {s₀ : RState} {f : Store → Option α} {Q : Store → α → Prop}
    (hs : KOKL P env fe s₀) (hf : ∀ a, f s₀.store = some a → Q s₀.store a) :
    Runs P env fe s₀ (Red.readS f) Q := by
  intro r s' hr
  obtain ⟨h1, rfl⟩ := Red.readS_ok.mp hr
  exact ⟨hs, Store.Ext.refl _, hf r h1⟩

/-! ## The fields of `IfaceOK`, word for word -/

/-- `Expr.instantiate1 b v` (CoreC `inst1M`). -/
theorem inst1H_runs {s₀ : RState} {b v : H} {B V : Expr}
    (hs : KOKL P env fe s₀) (hb : s₀.store.decodeE b = some B) (hv : s₀.store.decodeE v = some V) :
    Runs P env fe s₀ (inst1H b v) (fun st r => st.decodeE r = some (B.instantiate1 V)) := by
  unfold inst1H Red.inst1
  exact Red.runW_grows_runs hs (fun _ _ hrun => inst1W_spec hs.wf hb hv hrun)

/-- `Expr.instantiateList e vs.reverse` (CoreC `instListRevM`). -/
theorem instListRevH_runs {s₀ : RState} {e : H} {vs : Array H} {E : Expr} {Vs : List Expr}
    (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E)
    (hvs : vs.toList.map s₀.store.decodeE = Vs.map some) :
    Runs P env fe s₀ (instListRevH e vs)
      (fun st r => st.decodeE r = some (E.instantiateList Vs.reverse)) := by
  unfold instListRevH Red.instRev
  exact Red.runW_grows_runs hs (fun _ _ hrun => by
    have h := instRevW_spec hs.wf he (RML.argsDec_of_map hvs) hrun
    rw [Expr.instantiateRev_spec] at h
    simpa using h)

/-- `Expr.abstractRange e d k` (CoreC `abstractRangeM`). -/
theorem abstractRangeH_runs {s₀ : RState} {e : H} {E : Expr} (d j : Nat)
    (hctx : s₀.store.ctx = []) (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E) :
    Runs P env fe s₀ (abstractRangeH e d j) (fun st r => st.decodeE r = some (E.abstractRange d j)) :=
  Red.runW_grows_runs hs (fun _ _ hrun => absRangeW_spec hctx hs.wf he hrun)

/-- `Expr.abstract1 e d` (CoreC `abstract1M`). -/
theorem abstract1H_runs {s₀ : RState} {e : H} {E : Expr} (d : Nat)
    (hctx : s₀.store.ctx = []) (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E) :
    Runs P env fe s₀ (abstract1H e d) (fun st r => st.decodeE r = some (E.abstract1 d)) :=
  Red.runW_grows_runs hs (fun _ _ hrun => abs1W_spec hctx hs.wf he hrun)

/-- `e.instantiateLevelParams ks us` (CoreC `instLevelParamsM`): the level-list node is read, then the
walk `instLPW` runs on its level handles. -/
theorem instLevelParamsH_runs {s₀ : RState} {ks : List H} {us e : H} {Ks : List Name}
    {Us : List Level} {E : Expr} (hs : KOKL P env fe s₀) (hks : s₀.store.decNs ks = some Ks)
    (hus : s₀.store.decodeLs us = some Us) (he : s₀.store.decodeE e = some E) :
    Runs P env fe s₀ (instLevelParamsH ks us e)
      (fun st r => st.decodeE r = some (E.instantiateLevelParams Ks Us)) := by
  unfold instLevelParamsH
  refine Runs.bind_read (fun _ _ h => (Red.readS_ok.mp h).2) ?_
  intro usL h
  have hv := (Red.readS_ok.mp h).1
  obtain ⟨hs', hv', -, hl⟩ := decodeLs_inv hus
  rw [hv] at hv'
  cases hv'
  exact Red.runW_grows_runs hs (fun _ _ hrun =>
    instLPW_spec' hs.wf he (namesDec_of_mapM hks) hl hrun)

/-- `Expr.getAppFn`. -/
theorem getAppFnH_runs {s₀ : RState} {e : H} {E : Expr} (hs : KOKL P env fe s₀)
    (he : s₀.store.decodeE e = some E) :
    Runs P env fe s₀ (getAppFnH e) (fun st r => st.decodeE r = some E.getAppFn) := by
  unfold getAppFnH Red.appFn
  exact Red.readS_runs hs (fun _ hr => appFnS_decode he hr)

/-- `Expr.getAppArgs` (outermost last). -/
theorem getAppArgsH_runs {s₀ : RState} {e : H} {E : Expr} (hs : KOKL P env fe s₀)
    (he : s₀.store.decodeE e = some E) :
    Runs P env fe s₀ (getAppArgsH e) (fun st r => r.map st.decodeE = E.getAppArgs.map some) := by
  unfold getAppArgsH Red.appArgs
  exact Red.readS_runs hs (fun _ hl => by
    obtain ⟨hs', rfl, hdec⟩ := appArgsAccS_decode he hl
    rw [List.append_nil]
    exact RML.map_of_mapM hdec)

/-! ## The other wrappers, in the natural form -/

theorem instRevRangeH_runs {s₀ : RState} {e : H} {vs : Array H} {E : Expr} {Vs : List Expr}
    {s n d : Nat} (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E)
    (hvs : vs.toList.map s₀.store.decodeE = Vs.map some) :
    Runs P env fe s₀ (instRevRangeH e vs s n d)
      (fun st r => st.decodeE r = some (Expr.instantiateRevRange E Vs.toArray s n d)) := by
  unfold instRevRangeH Red.instRevRange
  exact Red.runW_grows_runs hs (fun _ _ hrun =>
    instRevRangeW_spec' hs.wf he (RML.argsDec_of_map hvs) hrun)

/-- A put of a backed entry into the instantiation memo. -/
theorem putInst_runs {s₁ : RState} {k : Handle} {vs : List Handle} {d : Nat} {r : Handle}
    {e : Expr} {es : List Expr} (hs : KOKL P env fe s₁) (hk : s₁.store.decodeE k = some e)
    (hvs : s₁.store.decodeList vs = some es)
    (hr : s₁.store.decodeE r = some (Expr.instantiateList e es d)) :
    Runs P env fe s₁ (putInst (k, vs, d) r) (fun _ _ => True) := by
  intro x s' h
  rw [putInst_run] at h
  cases h
  exact ⟨hs.putInst hk hvs hr, Store.Ext.refl _, trivial⟩

theorem instListH_runs' {s₀ : RState} {e : H} {vs : List H} {E : Expr} {Es : List Expr} {d : Nat}
    (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E)
    (hl : s₀.store.decodeList vs = some Es) :
    Runs P env fe s₀ (instListH e vs d)
      (fun st r => st.decodeE r = some (Expr.instantiateListC E Es d)) := by
  rw [Expr.instantiateListC_spec]
  have hget : ∀ s : RState, (get : RM RState) s = .ok (s, s) := fun _ => rfl
  unfold instListH
  refine Runs.bind_read (fun a s₁ h => by
    rw [hget] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm) ?_
  intro a ha
  rw [hget] at ha
  simp only [Except.ok.injEq, Prod.mk.injEq, and_true] at ha
  subst ha
  split
  · rename_i hcut
    exact Runs.pure' hs (by rw [iL_cut hs.wf he hcut]; exact he)
  · exact Red.runW_grows_runs hs (fun _ _ hrun =>
      instListW_spec hs.wf he (argsDec_of_decEs hl) hrun)

theorem instListH_runs {s₀ : RState} {e : H} {vs : List H} {E : Expr} {Es : List Expr} {d : Nat}
    (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E)
    (hvs : vs.map s₀.store.decodeE = Es.map some) :
    Runs P env fe s₀ (instListH e vs d) (fun st r => st.decodeE r = some (E.instantiateList Es d)) := by
  have h := instListH_runs' (d := d) hs he (RML.mapM_of_map hvs)
  rwa [Expr.instantiateListC_spec] at h

/-- `Expr.liftLooseBVarsC amount e c` (= `Expr.liftLooseBVars amount c e`). -/
theorem liftH_runs {s₀ : RState} {e : H} {E : Expr} (amount c : Nat) (hs : KOKL P env fe s₀)
    (he : s₀.store.decodeE e = some E) :
    Runs P env fe s₀ (liftH amount e c)
      (fun st r => st.decodeE r = some (Expr.liftLooseBVars amount c E)) :=
  Red.runW_grows_runs hs (fun _ _ hrun => liftLBW_spec hs.wf he hrun)

/-- `Expr.instantiateLiftC e vs d` (= `Expr.instantiateLift e vs d`). -/
theorem instLiftH_runs {s₀ : RState} {e : H} {vs : List H} {E : Expr} {Vs : List Expr} {d : Nat}
    (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E)
    (hvs : vs.map s₀.store.decodeE = Vs.map some) :
    Runs P env fe s₀ (instLiftH e vs d) (fun st r => st.decodeE r = some (E.instantiateLift Vs d)) :=
  Red.runW_grows_runs hs (fun _ _ hrun => instLiftW_spec hs.wf he (RML.valsDec_of_map hvs) hrun)

/-- `iotaNumArgs e 0` = the length of `Expr.getAppArgs`. -/
theorem getAppNumArgsH_runs {s₀ : RState} {e : H} {E : Expr} (hs : KOKL P env fe s₀)
    (he : s₀.store.decodeE e = some E) :
    Runs P env fe s₀ (getAppNumArgsH e) (fun _ n => n = E.getAppArgs.length) := by
  unfold getAppNumArgsH Red.numArgs
  exact Red.readS_runs hs (fun _ hn => by simpa using numArgsS_decode he hn)

/-- `Expr.mkAppN f args` (each `app` node interned, left to right). -/
theorem mkAppNH_runs :
    ∀ {args : List H} {s₀ : RState} {f : H} {F : Expr} {As : List Expr},
    KOKL P env fe s₀ → s₀.store.decodeE f = some F → args.map s₀.store.decodeE = As.map some →
    Runs P env fe s₀ (mkAppNH f args) (fun st r => st.decodeE r = some (Expr.mkAppN F As))
  | [], s₀, f, F, As, hs, hf, has => by
    cases As with
    | nil => exact Runs.pure' hs (by simpa [Expr.mkAppN] using hf)
    | cons _ _ => simp at has
  | a :: args, s₀, f, F, As, hs, hf, has => by
    cases As with
    | nil => simp at has
    | cons A As =>
      simp only [List.map_cons, List.cons.injEq] at has
      obtain ⟨ha, has⟩ := has
      show Runs P env fe s₀ (Red.mkAppN f (a :: args)) _
      rw [Red.mkAppN]
      have hm : Runs P env fe s₀ (Red.mkApp f a) (fun st h => st.decodeE h = some (F.app A)) :=
        Red.mkApp_runs hs hf ha
      refine Runs.bind hm ?_
      intro fa s₁ _ hs₁ hx₁ hfa
      have := mkAppNH_runs hs₁ hfa (RML.map_decodeE_ext hx₁ has)
      unfold mkAppNH at this
      simpa [Expr.mkAppN] using this

end ConLecheX86.Link
