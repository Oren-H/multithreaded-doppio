module

public import ConLecheX86.M3k.Knot
public import ConLecheX86.M3k.Grow
public import ConLecheX86.M3k.Levels
public import ConLecheX86.M3k.LevelsKeep
public import ConLecheX86.M4a.Core
public import ConLecheX86.M2.KOK
public import ConLecheX86.M2.Meta

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-- con-leche `ensureSortI`: whnf, then the level of the sort it is. -/
def ensureSortK (k : KnotH) (d : Nat) (i : Handle) : RM Handle := do
  let w ← k.whnf d i
  match (← get).store.viewE? w with
  | some (.sort u) => pure u
  | some _ => throw .reject
  | none => throw .exhausted

/-- **The core the declaration level calls**: the knot at the checker's fuel, plain tower. -/
def knotCore (mkB : EnvV → Bodies) : CoreI where
  CS := RState
  store := RState.store
  withStore := fun s st => { s with store := st }
  infer := fun V d h => (knotH V (mkB V) knotFuel false).infer d h
  inferW := fun V d h p => (mkB V).inferW false (knotH V (mkB V) knotFuel false) d h p
  ensureSort := fun V d h => ensureSortK (knotH V (mkB V) knotFuel false) d h
  defeq := fun V d a b => (knotH V (mkB V) knotFuel false).defeq d a b
  whnf := fun V d h => (knotH V (mkB V) knotFuel false).whnf d h
  isEquivL := isEquivLH
  leqL := leqLH
  bumpGen := fun s => { s with lgen := s.lgen + 1 }

end ConLecheX86.Model

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model Std.WP
open scoped Lean.Order

variable {mkB : EnvV → Bodies}

/-- What the arms prove, at every view: the five bodies meet their triples (`BodiesOK`). -/
def ArmsOK (mkB : EnvV → Bodies) : Prop :=
  ∀ {P env : Env} {fe : EnvV}, EnvWF env → BodiesOK P env fe (mkB fe)

theorem knotCore_spec_entry (hA : ArmsOK mkB) {P env : Env} {V : EnvV} (henv : EnvWF env) :
    KnotSpec P env V false (knotH V (mkB V) knotFuel false) :=
  L_RED_entry henv (hA henv)

theorem knotCore_infer (hA : ArmsOK mkB) {P env : Env} {s s' : RState} {V : EnvV} {d : Nat}
    {h r : Handle} {e : Expr} (henv : EnvWF env)
    (hk : KOKL P env V s) (hd : s.store.decodeE h = some e) (hw : Expr.WScoped d e)
    (hr : (knotCore mkB).infer V d h s = .ok (r, s')) :
    KOKL P env V s' ∧ s.store.Ext s'.store ∧
      ∃ v, s'.store.decodeE r = some v ∧ Expr.WScoped d v ∧
        (pureOps .verified).inferType env d e = .ok v :=
  triple_iff_run.mp ((knotCore_spec_entry hA henv).infer s d h e hk hd hw) r s' hr

theorem knotCore_inferW (hA : ArmsOK mkB) {P env : Env} {s s' : RState} {V : EnvV} {d : Nat}
    {h p r : Handle} {b : Bool} {e ep : Expr} (henv : EnvWF env)
    (hk : KOKL P env V s) (hd : s.store.decodeE h = some e) (hdp : s.store.decodeE p = some ep)
    (hw : Expr.WScoped d e) (hwp : Expr.WScoped d ep)
    (hr : (knotCore mkB).inferW V d h p s = .ok ((r, b), s')) :
    KOKL P env V s' ∧ s.store.Ext s'.store ∧
      ∃ T, Expr.WScoped d T ∧ (pureOps .verified).inferType env d e = .ok T ∧
        (b = false → s'.store.decodeE r = some T) ∧
        (b = true → r = p ∧ (pureOps .verified).isDefEq env d T ep = .ok true) :=
  triple_iff_run.mp ((hA henv).inferW false _ (knotCore_spec_entry hA henv) s d h p e ep hk hd hdp hw hwp) (r, b) s' hr

theorem knotCore_whnf (hA : ArmsOK mkB) {P env : Env} {s s' : RState} {V : EnvV} {d : Nat}
    {h r : Handle} {e : Expr} (henv : EnvWF env)
    (hk : KOKL P env V s) (hd : s.store.decodeE h = some e) (hw : Expr.WScoped d e)
    (hr : (knotCore mkB).whnf V d h s = .ok (r, s')) :
    KOKL P env V s' ∧ s.store.Ext s'.store ∧
      ∃ v, s'.store.decodeE r = some v ∧ Expr.WScoped d v ∧
        (pureOps .verified).whnf env d e = .ok v :=
  triple_iff_run.mp ((knotCore_spec_entry hA henv).whnf s d h e hk hd hw) r s' hr

theorem knotCore_defeq (hA : ArmsOK mkB) {P env : Env} {s s' : RState} {V : EnvV} {d : Nat}
    {a b : Handle} {ea eb : Expr} {x : Bool} (henv : EnvWF env)
    (hk : KOKL P env V s) (ha : s.store.decodeE a = some ea) (hb : s.store.decodeE b = some eb)
    (hwa : Expr.WScoped d ea) (hwb : Expr.WScoped d eb)
    (hr : (knotCore mkB).defeq V d a b s = .ok (x, s')) :
    KOKL P env V s' ∧ s.store.Ext s'.store ∧ (pureOps .verified).isDefEq env d ea eb = .ok x :=
  triple_iff_run.mp ((knotCore_spec_entry hA henv).defeq s d a b ea eb hk ha hb hwa hwb) x s' hr

/-- The run of `ensureSortK` after its whnf. -/
theorem ensureSortK_run (k : KnotH) (d : Nat) (i : Handle) (s₀ : RState) {r : Handle} {s' : RState}
    (hr : ensureSortK k d i s₀ = .ok (r, s')) :
    ∃ w, k.whnf d i s₀ = .ok (w, s') ∧ s'.store.viewE? w = some (.sort r) := by
  obtain ⟨w, s₁, h1, h2⟩ := rm_bind_run hr
  refine ⟨w, ?_⟩
  obtain ⟨g, s₂, h3, h4⟩ := rm_bind_run h2
  cases h3
  revert h4
  cases hv : s₁.store.viewE? w with
  | none => intro h4; cases h4
  | some v =>
    cases v <;> intro h4 <;> try cases h4
    all_goals exact ⟨h1, hv⟩

theorem knotCore_ensureSort (hA : ArmsOK mkB) {P env : Env} {s s' : RState} {V : EnvV} {d : Nat}
    {h r : Handle} {e : Expr} (henv : EnvWF env)
    (hk : KOKL P env V s) (hd : s.store.decodeE h = some e) (hw : Expr.WScoped d e)
    (hr : (knotCore mkB).ensureSort V d h s = .ok (r, s')) :
    KOKL P env V s' ∧ s.store.Ext s'.store ∧
      ∃ u, s'.store.decodeL r = some u ∧ (pureOps .verified).ensureSort env d e = .ok u := by
  obtain ⟨w, hwh, hv⟩ := ensureSortK_run _ d h s hr
  obtain ⟨hk', hx, v, hvd, -, hpure⟩ :=
    triple_iff_run.mp ((knotCore_spec_entry hA henv).whnf s d h e hk hd hw) w s' hwh
  refine ⟨hk', hx, ?_⟩
  have hdv := decodeE_of_view hk'.wf hv
  simp only at hdv
  rw [hvd] at hdv
  cases hu : s'.store.decodeL r with
  | none => rw [hu] at hdv; cases hdv
  | some u =>
    rw [hu] at hdv
    simp only [Option.map_some, Option.some.injEq] at hdv
    subst hdv
    refine ⟨u, rfl, ?_⟩
    show ensureSortCore .verified false env d e = .ok u
    simp only [ensureSortCore, ensureSort, pureFns]
    rw [hpure]
    rfl

theorem knotCore_isEquivL {P env : Env} {s s' : RState} {V : EnvV} {u v : Handle} {lu lv : Level}
    {r : Option Bool} (hk : KOKL P env V s) (hu : s.store.decodeL u = some lu)
    (hv : s.store.decodeL v = some lv) (hr : (knotCore mkB).isEquivL u v s = .ok (r, s')) :
    KOKL P env V s' ∧ s.store.Ext s'.store ∧ r = some (Level.isEquiv lu lv) :=
  isEquivLH_spec_extL hk hu hv hr

theorem knotCore_leqL {P env : Env} {s s' : RState} {V : EnvV} {u v : Handle} {lu lv : Level}
    {r : Option Bool} (hk : KOKL P env V s) (hu : s.store.decodeL u = some lu)
    (hv : s.store.decodeL v = some lv) (hr : (knotCore mkB).leqL u v s = .ok (r, s')) :
    KOKL P env V s' ∧ s.store.Ext s'.store ∧ r = some (Level.leq lu lv) := by
  obtain ⟨hk', hg, ho⟩ := leqLH_specL hk hu hv hr
  exact ⟨hk', hg.ext, ho⟩

/-- The install's meta words: the store differs only in `decl`, `natRes`, `strRes`. -/
theorem knotCore_metaOnly {P env : Env} {V : EnvV} {s : RState} {st' : Store}
    (hk : KOKL P env V s) (hm : s.store.MetaOnly st') (hres : st'.ResOK P)
    (hb : EnvOK st' V.base P) (hv : EnvOKV st' V env) :
    KOKL P env V { s with store := st' } :=
  hk.withStore (Kept.meta_WF hk.wf hm) (Kept.meta_ext hm).1 hres hb hv

/-- An intern between core calls keeps `KOK` (CoreSpec's `grow`; `KOK.grow`). -/
theorem knotCore_grow {P env : Env} {V : EnvV} {s : RState} {st' : Store} (hk : KOKL P env V s)
    (hg : Kept.Grows s.store st') (hwf : st'.WF) : KOKL P env V { s with store := st' } :=
  hk.grow hwf hg

theorem knotCore_boundary {pins : List NatOpPinSet} {ds : List Declaration} {P P' : Env} {V V' : EnvV}
    {s : RState} (hk : KOK P P V s) (hS : Kept.StoredFactsT P) (hrun : PureRun pins ds P P')
    (hb : EnvOK s.store V'.base P') (hv : EnvOKV s.store V' P') (hT : HeadEnv P') : KOK P' P' V' s :=
  Kept.KOK.boundary hk hS hrun hb hv hT

theorem knotCore_spec (hA : ArmsOK mkB) : CoreSpec (knotCore mkB) KOKL where
  infer := fun henv hk hd hw hr => knotCore_infer hA henv hk hd hw hr
  inferW := fun henv hk hd hdp hw hwp hr => knotCore_inferW hA henv hk hd hdp hw hwp hr
  ensureSort := fun henv hk hd hw hr => knotCore_ensureSort hA henv hk hd hw hr
  defeq := fun henv hk ha hb hwa hwb hr => knotCore_defeq hA henv hk ha hb hwa hwb hr
  whnf := fun henv hk hd hw hr => knotCore_whnf hA henv hk hd hw hr
  isEquivL := fun hk hu hv hr => knotCore_isEquivL hk hu hv hr
  leqL := fun hk hu hv hr => knotCore_leqL hk hu hv hr
  phase := fun hk h₁ h₂ hb hv hr =>
    { toKOK := { (Kept.KOK.phase hk.toKOK h₁ h₂ hb hv hr) with }, lok := hk.lok.bump hv }
  store_with := fun _ _ => rfl
  with_with := fun _ _ _ => rfl
  store_bump := fun _ => rfl
  bump := fun hk => { toKOK := { hk.toKOK with }, lok := hk.lok.bump hk.view }
  wf := fun hk => hk.wf
  base := fun hk => hk.base
  view := fun hk => hk.view
  res := fun hk => hk.res
  recs := fun hk => hk.tabC.recs
  grow := fun hk hg hwf => knotCore_grow hk hg hwf
  install := fun hk hov he hm hR hb hv hT =>
    { toKOK := Kept.KOK.installMeta hk.toKOK he hm hR hb hv hT
      lok := LOK.of_stale hv (fun i w hget =>
        ⟨fun l hl => Nat.lt_of_le_of_ne ((hk.lok.stamps i w hget).1 l hl) ((hk.lok.boundary hov i w hget).1 l hl),
         fun l hl => Nat.lt_of_le_of_ne ((hk.lok.stamps i w hget).2 l hl) ((hk.lok.boundary hov i w hget).2 l hl)⟩)
        (hk.lok.pairs_stale hov) }

end ConLecheX86.Link
