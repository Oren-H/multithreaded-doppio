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
    (hb : EnvOK s.store V'.base P') (hv : EnvOKV s.store V' P') (hT : HeadEnv P') (hS' : Kept.StoredFactsT P') : KOK P' P' V' s :=
  Kept.KOK.boundary hk hS hrun hb hv hT hS'

theorem up_of_strict {s : RState} (h : s.strict = true) : s.up = s := by
  cases s; cases h; rfl

/-- **What the core's seven questions owe the flag**: each is the same run with the openings' question on. -/
def KnotLaw (mkB : EnvV → Bodies) : Prop :=
  (∀ V d h, SameUp false ((knotCore mkB).infer V d h)) ∧ (∀ V d h p, SameUp false ((knotCore mkB).inferW V d h p)) ∧
  (∀ V d h, SameUp false ((knotCore mkB).ensureSort V d h)) ∧ (∀ V d x y, SameUp false ((knotCore mkB).defeq V d x y)) ∧
  (∀ V d h, SameUp false ((knotCore mkB).whnf V d h)) ∧ (∀ u v, SameUp false ((knotCore mkB).isEquivL u v)) ∧
  (∀ u v, SameUp false ((knotCore mkB).leqL u v))

/-- A question's answer, seen between two questions. -/
theorem kokB_of {b : Bool} {P env : Env} {V : EnvV} {s s' : RState} {α : Type} {c : RM α} {a : α} {A : Store → Prop} (hL : b = false → SameUp false c)
    (hk : KOKB b P env V s) (hr : c s = .ok (a, s'))
    (h : ∀ {t : RState}, c s.up = .ok (a, t) → KOKL P env V t ∧ s.up.store.Ext t.store ∧ A t.store) :
    KOKB b P env V s' ∧ s.store.Ext s'.store ∧ A s'.store := by
  have key : s'.strict = b ∧ c s.up = .ok (a, s'.up) := by
    cases b with
    | false => exact hL rfl s s' a hk.flag hk.closed hr
    | true =>
      have h1 : c s.up = .ok (a, s') := by rw [up_of_strict hk.flag]; exact hr
      have h2 := (h h1).1.strict
      exact ⟨h2, by rw [up_of_strict h2]; exact h1⟩
  obtain ⟨h3, h4, h5⟩ := h key.2
  exact ⟨⟨key.1, h4.ctx.trans hk.closed, h3⟩, h4, h5⟩

theorem knotCore_spec {b : Bool} (hA : ArmsOK mkB) (hL : b = false → KnotLaw mkB) : CoreSpec (knotCore mkB) (KOKB b) where
  infer := fun {_ env _ _ V d h r e} henv hk hd hw hr =>
    kokB_of (A := fun st => ∃ v, st.decodeE r = some v ∧ Expr.WScoped d v ∧ (pureOps .verified).inferType env d e = .ok v)
      (fun h0 => (hL h0).1 V d h) hk hr (knotCore_infer hA henv hk.up hd hw)
  inferW := fun {_ env _ _ V d h p r b' e ep} henv hk hd hdp hw hwp hr =>
    kokB_of (A := fun st => ∃ T, Expr.WScoped d T ∧ (pureOps .verified).inferType env d e = .ok T ∧ (b' = false → st.decodeE r = some T) ∧
        (b' = true → r = p ∧ (pureOps .verified).isDefEq env d T ep = .ok true))
      (fun h0 => (hL h0).2.1 V d h p) hk hr (knotCore_inferW hA henv hk.up hd hdp hw hwp)
  ensureSort := fun {_ env _ _ V d h r e} henv hk hd hw hr =>
    kokB_of (A := fun st => ∃ u, st.decodeL r = some u ∧ (pureOps .verified).ensureSort env d e = .ok u)
      (fun h0 => (hL h0).2.2.1 V d h) hk hr (knotCore_ensureSort hA henv hk.up hd hw)
  defeq := fun {_ env _ _ V d x y ea eb z} henv hk ha hb hwa hwb hr =>
    kokB_of (A := fun _ => (pureOps .verified).isDefEq env d ea eb = .ok z) (fun h0 => (hL h0).2.2.2.1 V d x y) hk hr
      (knotCore_defeq hA henv hk.up ha hb hwa hwb)
  whnf := fun {_ env _ _ V d h r e} henv hk hd hw hr =>
    kokB_of (A := fun st => ∃ v, st.decodeE r = some v ∧ Expr.WScoped d v ∧ (pureOps .verified).whnf env d e = .ok v)
      (fun h0 => (hL h0).2.2.2.2.1 V d h) hk hr (knotCore_whnf hA henv hk.up hd hw)
  isEquivL := fun {_ _ _ _ _ u v lu lv r} hk hu hv hr =>
    kokB_of (A := fun _ => r = some (Level.isEquiv lu lv)) (fun h0 => (hL h0).2.2.2.2.2.1 u v) hk hr (knotCore_isEquivL (mkB := mkB) hk.up hu hv)
  leqL := fun {_ _ _ _ _ u v lu lv r} hk hu hv hr =>
    kokB_of (A := fun _ => r = some (Level.leq lu lv)) (fun h0 => (hL h0).2.2.2.2.2.2 u v) hk hr (knotCore_leqL (mkB := mkB) hk.up hu hv)
  phase := fun hk h₁ h₂ hb hv hr =>
    { flag := hk.flag
      closed := hk.closed
      up := { toKOK := { (Kept.KOK.phase hk.up.toKOK h₁ h₂ hb hv hr) with }, lok := hk.up.lok.bump hv } }
  store_with := fun _ _ => rfl
  with_with := fun _ _ _ => rfl
  store_bump := fun _ => rfl
  bump := fun hk => ⟨hk.flag, hk.closed, { toKOK := { hk.up.toKOK with }, lok := hk.up.lok.bump hk.up.view }⟩
  wf := fun hk => hk.up.wf
  ctx := fun hk => hk.closed
  base := fun hk => hk.up.base
  view := fun hk => hk.up.view
  res := fun hk => hk.up.res
  recs := fun hk => ⟨hk.up.tabC.recs, hk.up.tabC.tele⟩
  grow := fun hk hg hwf => ⟨hk.flag, hg.ext.ctx.trans hk.closed, knotCore_grow hk.up hg hwf⟩
  install := fun hk hov he hm hR hb hv hT hS' =>
    { flag := hk.flag
      closed := (Kept.meta_ext hm).1.ctx.trans hk.closed
      up :=
        { toKOK := Kept.KOK.installMeta hk.up.toKOK he hm hR hb hv hT hS'
          lok := LOK.of_stale hv (fun i w hget =>
            ⟨fun l hl => Nat.lt_of_le_of_ne ((hk.up.lok.stamps i w hget).1 l hl) ((hk.up.lok.boundary hov i w hget).1 l hl),
             fun l hl => Nat.lt_of_le_of_ne ((hk.up.lok.stamps i w hget).2 l hl) ((hk.up.lok.boundary hov i w hget).2 l hl)⟩)
            (hk.up.lok.pairs_stale hov) hk.up.lok.at2 (hk.up.lok.pairs2_none hov) } }

end ConLecheX86.Link
