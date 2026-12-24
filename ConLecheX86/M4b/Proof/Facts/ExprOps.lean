-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module
public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Proof.Lit
public import ConLecheX86.M4b.Shim
public import ConLecheX86.M1.Link
public import ConLecheX86.M3a.Inst1Link
public import ConLecheX86.M3a.InstListLink
public import ConLecheX86.M3a.LiftLink
public import ConLecheX86.M3a.AbstractLink
public import ConLecheX86.M3a.LevelInstLink
public import ConLecheX86.M2.ResOK
public import Std.WP

@[expose] public section

namespace ConLecheX86.Link.Ind.Facts

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Link Std.WP
open scoped Lean.Order

/-! ## `ExprOps`: the answer relations and the list facts (store only) -/

namespace ExprOps

/-- con-ron `ExprOps.denoteBL`: the denotation of a BINDER list. -/
def denoteBL (st : Store) : List Handle → Option (List Expr)
  | [] => some []
  | t :: bs =>
    match st.decodeE t, denoteBL st bs with
    | some x, some xs => some (x :: xs)
    | _, _ => none

/-- con-ron `ExprOps.denoteBP`: the denotation of `stripLams`' result shape. -/
def denoteBP (st : Store) : Option (List Handle × Handle) →
    Option (Option (List Expr × Expr))
  | none => some none
  | some (bs, e) =>
    match denoteBL st bs, st.decodeE e with
    | some xs, some x => some (some (xs, x))
    | _, _ => none

/-- con-ron `ExprOps.RelBP`: the answer relation at `stripLams`/`stripPis`' result
shape. -/
def RelBP (f : Expr → Option (List Expr × Expr))
    (st : Store) (c : Handle) (st' : Store)
    (r : Option (List Handle × Handle)) : Prop :=
  ∀ e, st.decodeE c = some e → denoteBP st' r = some (f e)

/-- con-ron `ExprOps.Inst1At`: `RelE (fun e => e.instantiate1 ve d)`. -/
abbrev Inst1At (ve : Expr) (d : Nat) : Store → Handle → Store → Handle → Prop :=
  fun st c st' r => ∀ e, st.decodeE c = some e → st'.decodeE r = some (e.instantiate1 ve d)

/-- con-ron `ExprOps.InstLAt`: `RelE (fun e => e.instantiateList ws d)`. -/
abbrev InstLAt (ws : List Expr) (d : Nat) : Store → Handle → Store → Handle → Prop :=
  fun st c st' r => ∀ e, st.decodeE c = some e → st'.decodeE r = some (e.instantiateList ws d)

/-- con-ron `ExprOps.LiftAt`: `RelE (Expr.liftLooseBVars amount c)`. -/
abbrev LiftAt (amount c : Nat) : Store → Handle → Store → Handle → Prop :=
  fun st h st' r => ∀ e, st.decodeE h = some e → st'.decodeE r = some (Expr.liftLooseBVars amount c e)

/-- con-ron `ExprOps.InstLiftAt`: `RelE (fun e => e.instantiateLift ws d)`. -/
abbrev InstLiftAt (ws : List Expr) (d : Nat) : Store → Handle → Store → Handle → Prop :=
  fun st c st' r => ∀ e, st.decodeE c = some e → st'.decodeE r = some (e.instantiateLift ws d)

/-- con-ron `ExprOps.InstLVec`: the push-order vector `vs` denotes the pure walk's list
`ws` (its REVERSE, innermost first). -/
def InstLVec (st : Store) (vs : Array Handle) (ws : List Expr) : Prop :=
  vs.toList.mapM st.decodeE = some ws.reverse

end ExprOps

/-! ## Helpers: the triple at a pinned state is a statement about runs -/

section Aux

variable {σ : Type} [IndCtx σ]

/-- con-ron `AM.of_run`, a local copy (the Decode group has `AM.of_run`). -/
theorem ExprOpsAux.of_run {α : Type} {prog : AM σ α} {s s' : σ} {a : α}
    {P : σ → Prop} {Q : α → σ → Prop}
    (hp : P s) (h : prog s = .ok (a, s'))
    (hwp : ⦃fun s => P s⦄ prog ⦃fun r s'' => Q r s''; ⊤⦄) : Q a s' := by
  have hs := hwp.le_wp s hp
  rw [StateT.wp_apply_eq, StateT.run, h, Except.wp_apply_eq, Lean.Order.pushExcept_ok] at hs
  exact hs

/-- con-ron `AM.triple_of_run`: a triple from a statement about every accepting run. -/
theorem ExprOpsAux.triple_of_run {α : Type} {prog : AM σ α} {P : σ → Prop} {Q : α → σ → Prop}
    (h : ∀ (s : σ) (a : α) (s' : σ), P s → prog s = .ok (a, s') → Q a s') :
    ⦃fun s => P s⦄ prog ⦃fun r s'' => Q r s''; ⊤⦄ := by
  refine ⟨fun s hp => ?_⟩
  rw [StateT.wp_apply_eq, StateT.run, Except.wp_apply_eq]
  cases hc : prog s with
  | ok r => obtain ⟨v, s'⟩ := r; exact h s v s' hp hc
  | error e =>
    rw [Lean.Order.pushExcept_error, Lean.Order.top_apply, Lean.Order.top_prop_eq]; trivial

/-- con-ron `Arena.denoteEView`: the decode of a node VIEW, its children decoded
(the right side of M1's `decodeE_of_view`). -/
def ExprOpsAux.denoteEView (st : Store) (h : Handle) : NodeE → Option Expr
  | .bvar i => some (.bvar i)
  | .fvar idx ty => (st.decodeE ty).map (.fvar (Store.numIn st.ctx h idx))
  | .sort u => (st.decodeL u).map .sort
  | .const n us => opt2 Expr.const (st.decodeN n) (st.decodeLs us)
  | .app f a => opt2 Expr.app (st.decodeE f) (st.decodeE a)
  | .lam ty b => opt2 Expr.lam (st.decodeE ty) (st.decodeE b)
  | .forallE ty b => opt2 Expr.forallE (st.decodeE ty) (st.decodeE b)
  | .letE ty w b => opt3 Expr.letE (st.decodeE ty) (st.decodeE w) (st.decodeE b)
  | .natLit n => some (.lit (.natVal n))
  | .strLit x => if x < byteMark then (st.decodeS x).map (fun s => .lit (.strVal s))
    else (st.decodeB (x - byteMark)).map (fun b => .lit (.byteArrayVal b))
  | .proj sn i e => opt2 (fun n x => Expr.proj n i x) (st.decodeN sn) (st.decodeE e)

/-- con-ron `denoteE_view_eq`, at `ExprOpsAux.denoteEView`: M1's
`decodeE_of_view`. -/
theorem ExprOpsAux.decodeE_view_eq {st : Store} (hwf : st.WF) {h : Handle} {w : NodeE}
    (hw : st.viewE? h = some w) : st.decodeE h = ExprOpsAux.denoteEView st h w := by
  rw [decodeE_of_view hwf hw]
  cases w <;> rfl

/-- What a node over bytes reads as is a literal. -/
theorem ExprOpsAux.denoteEView_bytes {st : Store} {g k : Handle} {x : Expr}
    (h : ExprOpsAux.denoteEView st g (.strLit k) = some x) : ∃ l, x = .lit l := by
  simp only [ExprOpsAux.denoteEView] at h
  split at h <;> (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨_, rfl⟩)

theorem ExprOpsAux.bind_ok {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ}
    {b : β} (h : (x >>= f) s = .ok (b, s')) :
    ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok p => obtain ⟨a, s₁⟩ := p; intro h; exact ⟨a, s₁, rfl, h⟩

theorem ExprOpsAux.pure_ok {α : Type} {a b : α} {s s' : σ}
    (h : (pure a : AM σ α) s = .ok (b, s')) : b = a ∧ s' = s := by
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem ExprOpsAux.fail_ok {α : Type} {e : Ind.CheckError} {s s' : σ} {a : α}
    (h : (fail e : AM σ α) s = .ok (a, s')) : False := nomatch h

def ExprOpsAux.tagV : NodeE → ETag
  | .bvar _ => .bvar | .fvar _ _ => .fvar | .sort _ => .sort | .const _ _ => .const | .app _ _ => .app
  | .lam _ _ => .lam | .forallE _ _ => .forallE | .letE _ _ _ => .letE | .natLit _ => .lit | .strLit _ => .lit
  | .proj _ _ _ => .proj

theorem ExprOpsAux.tagOf_apply (h : Handle) (s : σ) :
    (tagOf h : AM σ ETag) s = match (IndCtx.store s).viewE? h with
      | some v => .ok (ExprOpsAux.tagV v, s)
      | none => (failDanglingE : AM σ ETag) s := by
  unfold tagOf
  show (match (IndCtx.store s).viewE? h with
    | some (.bvar _) => pure .bvar
    | some (.fvar _ _) => pure .fvar
    | some (.sort _) => pure .sort
    | some (.const _ _) => pure .const
    | some (.app _ _) => pure .app
    | some (.lam _ _) => pure .lam
    | some (.forallE _ _) => pure .forallE
    | some (.letE _ _ _) => pure .letE
    | some (.natLit _) | some (.strLit _) => pure .lit
    | some (.proj _ _ _) => pure .proj
    | none => failDanglingE : AM σ ETag) s = _
  generalize (IndCtx.store s).viewE? h = o
  rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl

theorem ExprOpsAux.tagOf_ok {h : Handle} {s s' : σ} {t : ETag}
    (hr : (tagOf h : AM σ ETag) s = .ok (t, s')) :
    s' = s ∧ ∃ v, (IndCtx.store s).viewE? h = some v ∧ t = ExprOpsAux.tagV v := by
  rw [ExprOpsAux.tagOf_apply] at hr
  revert hr
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro hr; exact nomatch hr
  | some v => intro hr; cases hr; exact ⟨rfl, v, rfl, rfl⟩

theorem ExprOpsAux.viewApp_apply (h : Handle) (s : σ) :
    (viewApp h : AM σ (Option (Handle × Handle))) s =
      .ok (match (IndCtx.store s).viewE? h with | some (.app f a) => some (f, a) | _ => none, s) := by
  show (match (IndCtx.store s).viewE? h with | some (.app f a) => pure (some (f, a)) | _ => pure none : AM σ _) s = _
  generalize (IndCtx.store s).viewE? h = o
  rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl

def ExprOpsAux.tagE : Expr → ETag
  | .bvar _ => .bvar | .fvar _ _ => .fvar | .sort _ => .sort | .const _ _ => .const | .app _ _ => .app
  | .lam _ _ => .lam | .forallE _ _ => .forallE | .letE _ _ _ => .letE | .lit _ => .lit
  | .proj _ _ _ => .proj

theorem ExprOpsAux.tag_dec {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} {x : Expr}
    (hv : st.viewE? h = some v) (hd : st.decodeE h = some x) :
    ExprOpsAux.tagE x = ExprOpsAux.tagV v := by
  rw [ExprOpsAux.decodeE_view_eq hwf hv] at hd
  cases v
  case strLit k => obtain ⟨_, rfl⟩ := ExprOpsAux.denoteEView_bytes hd; rfl
  all_goals simp only [ExprOpsAux.denoteEView, opt2_eq_some, opt3_eq_some, Option.map_eq_some_iff,
    Option.some.injEq] at hd
  all_goals (try obtain ⟨_, _, _, _, rfl⟩ := hd) <;> (try obtain ⟨_, _, _, _, _, _, rfl⟩ := hd) <;>
    (try obtain ⟨_, _, rfl⟩ := hd) <;> (try subst hd) <;> rfl

/-- the app view's decode -/
theorem ExprOpsAux.dec_app {st : Store} (hwf : st.WF) {h f a : Handle} {x : Expr}
    (hv : st.viewE? h = some (.app f a)) (hd : st.decodeE h = some x) :
    ∃ ef ea, x = .app ef ea ∧ st.decodeE f = some ef ∧ st.decodeE a = some ea := by
  rw [ExprOpsAux.decodeE_view_eq hwf hv] at hd
  obtain ⟨ef, ea, h1, h2, rfl⟩ := opt2_eq_some.1 hd
  exact ⟨ef, ea, rfl, h1, h2⟩

theorem ExprOpsAux.dec_forallE {st : Store} (hwf : st.WF) {h ty b : Handle} {x : Expr}
    (hv : st.viewE? h = some (.forallE ty b)) (hd : st.decodeE h = some x) :
    ∃ et eb, x = .forallE et eb ∧ st.decodeE ty = some et ∧ st.decodeE b = some eb := by
  rw [ExprOpsAux.decodeE_view_eq hwf hv] at hd
  obtain ⟨ef, ea, h1, h2, rfl⟩ := opt2_eq_some.1 hd
  exact ⟨ef, ea, rfl, h1, h2⟩

theorem ExprOpsAux.dec_lam {st : Store} (hwf : st.WF) {h ty b : Handle} {x : Expr}
    (hv : st.viewE? h = some (.lam ty b)) (hd : st.decodeE h = some x) :
    ∃ et eb, x = .lam et eb ∧ st.decodeE ty = some et ∧ st.decodeE b = some eb := by
  rw [ExprOpsAux.decodeE_view_eq hwf hv] at hd
  obtain ⟨ef, ea, h1, h2, rfl⟩ := opt2_eq_some.1 hd
  exact ⟨ef, ea, rfl, h1, h2⟩

theorem ExprOpsAux.dec_fvar {st : Store} (hwf : st.WF) {h ty : Handle} {i : Nat} {x : Expr}
    (hv : st.viewE? h = some (.fvar i ty)) (hd : st.decodeE h = some x) :
    ∃ et, x = .fvar (Store.numIn st.ctx h i) et ∧ st.decodeE ty = some et := by
  rw [ExprOpsAux.decodeE_view_eq hwf hv] at hd
  obtain ⟨et, h1, rfl⟩ := Option.map_eq_some_iff.1 hd
  exact ⟨et, rfl, h1⟩

theorem ExprOpsAux.tagV_app {v : NodeE} (h : ExprOpsAux.tagV v = .app) : ∃ f a, v = .app f a := by
  cases v <;> simp [ExprOpsAux.tagV] at h ⊢

theorem ExprOpsAux.tagV_forallE {v : NodeE} (h : ExprOpsAux.tagV v = .forallE) :
    ∃ ty b, v = .forallE ty b := by
  cases v <;> simp [ExprOpsAux.tagV] at h ⊢

theorem ExprOpsAux.tagV_lam {v : NodeE} (h : ExprOpsAux.tagV v = .lam) : ∃ ty b, v = .lam ty b := by
  cases v <;> simp [ExprOpsAux.tagV] at h ⊢

theorem ExprOpsAux.tagV_fvar {v : NodeE} (h : ExprOpsAux.tagV v = .fvar) : ∃ i ty, v = .fvar i ty := by
  cases v <;> simp [ExprOpsAux.tagV] at h ⊢

theorem ExprOpsAux.viewBind_apply (h : Handle) (s : σ) :
    (viewBind h : AM σ (Option (Handle × Handle))) s =
      .ok (match (IndCtx.store s).viewE? h with
        | some (.lam t b) | some (.forallE t b) => some (t, b) | _ => none, s) := by
  show (match (IndCtx.store s).viewE? h with
    | some (.lam t b) | some (.forallE t b) => pure (some (t, b)) | _ => pure none : AM σ _) s = _
  generalize (IndCtx.store s).viewE? h = o
  rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl

theorem ExprOpsAux.viewFVarTy_apply (h : Handle) (s : σ) :
    (viewFVarTy h : AM σ (Option Handle)) s =
      .ok (match (IndCtx.store s).viewE? h with | some (.fvar _ t) => some t | _ => none, s) := by
  show (match (IndCtx.store s).viewE? h with | some (.fvar _ t) => pure (some t) | _ => pure none : AM σ _) s = _
  generalize (IndCtx.store s).viewE? h = o
  rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl

theorem ExprOpsAux.getAppFn_run : ∀ (fuel : Nat) {s s' : σ} {h r : Handle}, (IndCtx.store s).WF →
    (Ind.getAppFn fuel h : AM σ Handle) s = .ok (r, s') →
    s' = s ∧ ∀ x, (IndCtx.store s).decodeE h = some x →
      (IndCtx.store s).decodeE r = some (Expr.getAppFn x)
  | 0, s, s', h, r, _, hr => absurd hr (fun hc => ExprOpsAux.fail_ok hc)
  | fuel + 1, s, s', h, r, hwf, hr => by
    simp only [Ind.getAppFn] at hr
    obtain ⟨t, s1, h1, h2⟩ := ExprOpsAux.bind_ok hr
    obtain ⟨rfl, v, hv, rfl⟩ := ExprOpsAux.tagOf_ok h1
    by_cases ht : ExprOpsAux.tagV v = .app
    · obtain ⟨f, a, rfl⟩ := ExprOpsAux.tagV_app ht
      rw [ite_eq_left (by rfl)] at h2
      obtain ⟨o, s2, h3, h4⟩ := ExprOpsAux.bind_ok h2
      rw [ExprOpsAux.viewApp_apply, hv] at h3; cases h3
      obtain ⟨rfl, ih⟩ := ExprOpsAux.getAppFn_run fuel hwf h4
      refine ⟨rfl, fun x hx => ?_⟩
      obtain ⟨ef, ea, rfl, hf, -⟩ := ExprOpsAux.dec_app hwf hv hx
      simp only [Expr.getAppFn]; exact ih _ hf
    · rw [ite_eq_right (by simpa using ht)] at h2
      obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h2
      refine ⟨rfl, fun x hx => ?_⟩
      have htx := ExprOpsAux.tag_dec hwf hv hx
      rw [hx]; congr 1
      cases x <;> simp_all [Expr.getAppFn, ExprOpsAux.tagE]

theorem ExprOpsAux.mapM_length {st : Store} :
    ∀ (l : List Handle) (es : List Expr),
      l.mapM st.decodeE = some es → es.length = l.length := by
  intro l
  induction l with
  | nil => intro es h; simp at h; simp [← h]
  | cons a as ih =>
    intro es h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, -, ys, hys, rfl⟩ := h
    simp [ih ys hys]

theorem ExprOpsAux.mapM_getElem? {st : Store} :
    ∀ (l : List Handle) (es : List Expr),
      l.mapM st.decodeE = some es → ∀ (i : Nat) (x : Handle),
        l[i]? = some x → ∃ y, es[i]? = some y ∧ st.decodeE x = some y := by
  intro l
  induction l with
  | nil => intro es _ i x hx; simp at hx
  | cons a as ih =>
    intro es h i x hx
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    cases i with
    | zero => simp at hx; subst hx; exact ⟨y, rfl, hy⟩
    | succ i => simp at hx; exact ih ys hys i x hx

theorem ExprOpsAux.mapM_snoc {st : Store} {a : Handle} {ea : Expr}
    (ha : st.decodeE a = some ea) :
    ∀ (rs : List Handle) (xs : List Expr),
      rs.mapM st.decodeE = some xs →
        (rs ++ [a]).mapM st.decodeE = some (xs ++ [ea]) := by
  intro rs xs h
  simp [List.mapM_append, h, ha]

theorem ExprOpsAux.getAppArgs_run : ∀ (fuel : Nat) {s s' : σ} {h : Handle} {rs : List Handle},
    (IndCtx.store s).WF →
    (Ind.getAppArgs fuel h : AM σ (List Handle)) s = .ok (rs, s') →
    s' = s ∧ ∀ x, (IndCtx.store s).decodeE h = some x →
      rs.mapM (IndCtx.store s).decodeE = some (Expr.getAppArgs x)
  | 0, s, s', h, r, _, hr => absurd hr (fun hc => ExprOpsAux.fail_ok hc)
  | fuel + 1, s, s', h, r, hwf, hr => by
    simp only [Ind.getAppArgs] at hr
    obtain ⟨t, s1, h1, h2⟩ := ExprOpsAux.bind_ok hr
    obtain ⟨rfl, v, hv, rfl⟩ := ExprOpsAux.tagOf_ok h1
    by_cases ht : ExprOpsAux.tagV v = .app
    · obtain ⟨f, a, rfl⟩ := ExprOpsAux.tagV_app ht
      rw [ite_eq_left (by rfl)] at h2
      obtain ⟨o, s2, h3, h4⟩ := ExprOpsAux.bind_ok h2
      rw [ExprOpsAux.viewApp_apply, hv] at h3; cases h3
      obtain ⟨as, s3, h5, h6⟩ := ExprOpsAux.bind_ok h4
      obtain ⟨rfl, ih⟩ := ExprOpsAux.getAppArgs_run fuel hwf h5
      obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h6
      refine ⟨rfl, fun x hx => ?_⟩
      obtain ⟨ef, ea, rfl, hf, ha⟩ := ExprOpsAux.dec_app hwf hv hx
      simp only [Expr.getAppArgs]; exact ExprOpsAux.mapM_snoc ha _ _ (ih _ hf)
    · rw [ite_eq_right (by simpa using ht)] at h2
      obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h2
      refine ⟨rfl, fun x hx => ?_⟩
      have htx := ExprOpsAux.tag_dec hwf hv hx
      cases x <;> simp_all [Expr.getAppArgs, ExprOpsAux.tagE]

theorem ExprOpsAux.piResult_run : ∀ (fuel : Nat) {s s' : σ} {h r : Handle}, (IndCtx.store s).WF →
    (Ind.piResult fuel h : AM σ Handle) s = .ok (r, s') →
    s' = s ∧ ∀ x, (IndCtx.store s).decodeE h = some x →
      (IndCtx.store s).decodeE r = some (Expr.piResult x)
  | 0, s, s', h, r, _, hr => absurd hr (fun hc => ExprOpsAux.fail_ok hc)
  | fuel + 1, s, s', h, r, hwf, hr => by
    simp only [Ind.piResult] at hr
    obtain ⟨t, s1, h1, h2⟩ := ExprOpsAux.bind_ok hr
    obtain ⟨rfl, v, hv, rfl⟩ := ExprOpsAux.tagOf_ok h1
    by_cases ht : ExprOpsAux.tagV v = .forallE
    · obtain ⟨ty, b, rfl⟩ := ExprOpsAux.tagV_forallE ht
      rw [ite_eq_left (by rfl)] at h2
      obtain ⟨o, s2, h3, h4⟩ := ExprOpsAux.bind_ok h2
      rw [ExprOpsAux.viewBind_apply, hv] at h3; cases h3
      obtain ⟨rfl, ih⟩ := ExprOpsAux.piResult_run fuel hwf h4
      refine ⟨rfl, fun x hx => ?_⟩
      obtain ⟨et, eb, rfl, -, hb⟩ := ExprOpsAux.dec_forallE hwf hv hx
      simp only [Expr.piResult]; exact ih _ hb
    · rw [ite_eq_right (by simpa using ht)] at h2
      obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h2
      refine ⟨rfl, fun x hx => ?_⟩
      have htx := ExprOpsAux.tag_dec hwf hv hx
      rw [hx]; congr 1
      cases x <;> simp_all [Expr.piResult, ExprOpsAux.tagE]

theorem ExprOpsAux.fvarTypeD_run {s s' : σ} {h r : Handle} : (IndCtx.store s).WF →
    (Ind.fvarTypeD h : AM σ Handle) s = .ok (r, s') →
    s' = s ∧ ∀ x, (IndCtx.store s).decodeE h = some x →
      (IndCtx.store s).decodeE r = some (Expr.fvarTypeD x) := by
  intro hwf hr
  simp only [Ind.fvarTypeD] at hr
  obtain ⟨t, s1, h1, h2⟩ := ExprOpsAux.bind_ok hr
  obtain ⟨rfl, v, hv, rfl⟩ := ExprOpsAux.tagOf_ok h1
  by_cases ht : ExprOpsAux.tagV v = .fvar
  · obtain ⟨i, ty, rfl⟩ := ExprOpsAux.tagV_fvar ht
    rw [ite_eq_left (by rfl)] at h2
    obtain ⟨o, s2, h3, h4⟩ := ExprOpsAux.bind_ok h2
    rw [ExprOpsAux.viewFVarTy_apply, hv] at h3; cases h3
    obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h4
    refine ⟨rfl, fun x hx => ?_⟩
    obtain ⟨et, rfl, hty⟩ := ExprOpsAux.dec_fvar hwf hv hx
    simp only [Expr.fvarTypeD]; exact hty
  · rw [ite_eq_right (by simpa using ht)] at h2
    obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h2
    refine ⟨rfl, fun x hx => ?_⟩
    have htx := ExprOpsAux.tag_dec hwf hv hx
    rw [hx]; congr 1
    cases x <;> simp_all [Expr.fvarTypeD, ExprOpsAux.tagE]

theorem ExprOpsAux.denoteBP_some {st : Store} {bs : List Handle} {e : Handle} {y : Option (List Expr × Expr)}
    (h : ExprOps.denoteBP st (some (bs, e)) = some y) :
    ∃ xs x, ExprOps.denoteBL st bs = some xs ∧ st.decodeE e = some x ∧ y = some (xs, x) := by
  simp only [ExprOps.denoteBP] at h
  revert h
  cases h1 : ExprOps.denoteBL st bs <;> cases h2 : st.decodeE e <;> simp <;> exact fun h => h.symm

theorem ExprOpsAux.stripPis_run : ∀ (k : Nat) {s s' : σ} {h : Handle} {r : Option (List Handle × Handle)},
    (IndCtx.store s).WF →
    (Ind.stripPis k h : AM σ _) s = .ok (r, s') →
    s' = s ∧ ExprOps.RelBP (Expr.stripPis k) (IndCtx.store s) h (IndCtx.store s) r
  | 0, s, s', h, r, hwf, hr => by
    simp only [Ind.stripPis] at hr
    obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok hr
    refine ⟨rfl, fun x hx => ?_⟩
    simp [ExprOps.denoteBP, ExprOps.denoteBL, hx, Expr.stripPis]
  | k + 1, s, s', h, r, hwf, hr => by
    simp only [Ind.stripPis] at hr
    obtain ⟨t, s1, h1, h2⟩ := ExprOpsAux.bind_ok hr
    obtain ⟨rfl, v, hv, rfl⟩ := ExprOpsAux.tagOf_ok h1
    by_cases ht : ExprOpsAux.tagV v = .forallE
    · obtain ⟨ty, b, rfl⟩ := ExprOpsAux.tagV_forallE ht
      rw [ite_eq_left (by rfl)] at h2
      obtain ⟨o, s2, h3, h4⟩ := ExprOpsAux.bind_ok h2
      rw [ExprOpsAux.viewBind_apply, hv] at h3; cases h3
      obtain ⟨o2, s3, h5, h6⟩ := ExprOpsAux.bind_ok h4
      obtain ⟨rfl, ih⟩ := ExprOpsAux.stripPis_run k hwf h5
      refine ⟨?_, fun x hx => ?_⟩
      · cases o2 <;> exact (ExprOpsAux.pure_ok h6).2
      obtain ⟨et, eb, rfl, hty, hb⟩ := ExprOpsAux.dec_forallE hwf hv hx
      have ihb := ih eb hb
      cases o2 with
      | none =>
        obtain ⟨rfl, -⟩ := ExprOpsAux.pure_ok h6
        simp only [ExprOps.denoteBP, Option.some.injEq] at ihb
        simp [ExprOps.denoteBP, Expr.stripPis, ← ihb]
      | some p =>
        obtain ⟨bs, e⟩ := p
        obtain ⟨rfl, -⟩ := ExprOpsAux.pure_ok h6
        obtain ⟨xs, y, hxs, hy, hq⟩ := ExprOpsAux.denoteBP_some ihb
        simp [ExprOps.denoteBP, ExprOps.denoteBL, Expr.stripPis, hq, hxs, hy, hty]
    · rw [ite_eq_right (by simpa using ht)] at h2
      obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h2
      refine ⟨rfl, fun x hx => ?_⟩
      have htx := ExprOpsAux.tag_dec hwf hv hx
      cases x <;> simp_all [Expr.stripPis, ExprOpsAux.tagE, ExprOps.denoteBP]

theorem ExprOpsAux.stripLams_run : ∀ (k : Nat) {s s' : σ} {h : Handle} {r : Option (List Handle × Handle)},
    (IndCtx.store s).WF →
    (Ind.stripLams k h : AM σ _) s = .ok (r, s') →
    s' = s ∧ ExprOps.RelBP (Expr.stripLams k) (IndCtx.store s) h (IndCtx.store s) r
  | 0, s, s', h, r, hwf, hr => by
    simp only [Ind.stripLams] at hr
    obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok hr
    refine ⟨rfl, fun x hx => ?_⟩
    simp [ExprOps.denoteBP, ExprOps.denoteBL, hx, Expr.stripLams]
  | k + 1, s, s', h, r, hwf, hr => by
    simp only [Ind.stripLams] at hr
    obtain ⟨t, s1, h1, h2⟩ := ExprOpsAux.bind_ok hr
    obtain ⟨rfl, v, hv, rfl⟩ := ExprOpsAux.tagOf_ok h1
    by_cases ht : ExprOpsAux.tagV v = .lam
    · obtain ⟨ty, b, rfl⟩ := ExprOpsAux.tagV_lam ht
      rw [ite_eq_left (by rfl)] at h2
      obtain ⟨o, s2, h3, h4⟩ := ExprOpsAux.bind_ok h2
      rw [ExprOpsAux.viewBind_apply, hv] at h3; cases h3
      obtain ⟨o2, s3, h5, h6⟩ := ExprOpsAux.bind_ok h4
      obtain ⟨rfl, ih⟩ := ExprOpsAux.stripLams_run k hwf h5
      refine ⟨?_, fun x hx => ?_⟩
      · cases o2 <;> exact (ExprOpsAux.pure_ok h6).2
      obtain ⟨et, eb, rfl, hty, hb⟩ := ExprOpsAux.dec_lam hwf hv hx
      have ihb := ih eb hb
      cases o2 with
      | none =>
        obtain ⟨rfl, -⟩ := ExprOpsAux.pure_ok h6
        simp only [ExprOps.denoteBP, Option.some.injEq] at ihb
        simp [ExprOps.denoteBP, Expr.stripLams, ← ihb]
      | some p =>
        obtain ⟨bs, e⟩ := p
        obtain ⟨rfl, -⟩ := ExprOpsAux.pure_ok h6
        obtain ⟨xs, y, hxs, hy, hq⟩ := ExprOpsAux.denoteBP_some ihb
        simp [ExprOps.denoteBP, ExprOps.denoteBL, Expr.stripLams, hq, hxs, hy, hty]
    · rw [ite_eq_right (by simpa using ht)] at h2
      obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h2
      refine ⟨rfl, fun x hx => ?_⟩
      have htx := ExprOpsAux.tag_dec hwf hv hx
      cases x <;> simp_all [Expr.stripLams, ExprOpsAux.tagE, ExprOps.denoteBP]

theorem ExprOpsAux.view_apply (h : Handle) (s : σ) :
    (view h : AM σ NodeE) s = match (IndCtx.store s).viewE? h with
      | some v => .ok (v, s)
      | none => (fail (.internal "arena: dangling expression handle") : AM σ NodeE) s := by
  show (match (IndCtx.store s).viewE? h with
    | some v => pure v | none => fail (.internal "arena: dangling expression handle") : AM σ NodeE) s = _
  generalize (IndCtx.store s).viewE? h = o
  cases o <;> rfl

theorem ExprOpsAux.view_ok {h : Handle} {s s' : σ} {v : NodeE}
    (hr : (view h : AM σ NodeE) s = .ok (v, s')) : s' = s ∧ (IndCtx.store s).viewE? h = some v := by
  rw [ExprOpsAux.view_apply] at hr
  revert hr
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro hr; exact nomatch hr
  | some w => intro hr; cases hr; exact ⟨rfl, rfl⟩

/-- the memo of a range walk holds the range of the decode at every key, as `φ` sees it -/
def ExprOpsAux.RMemo (φ : Nat → Nat) (f : Expr → Nat) (st : Store) (memo : Std.HashMap Handle Nat) : Prop :=
  ∀ h n, memo[h]? = some n → ∀ x, st.decodeE h = some x → φ n = φ (f x)

theorem ExprOpsAux.RMemo.empty (φ : Nat → Nat) (f : Expr → Nat) (st : Store) : ExprOpsAux.RMemo φ f st ∅ := by
  intro h n hn; simp at hn

theorem ExprOpsAux.RMemo.insert {φ : Nat → Nat} {f : Expr → Nat} {st : Store} {memo : Std.HashMap Handle Nat}
    {h : Handle} {n : Nat} (hm : ExprOpsAux.RMemo φ f st memo)
    (hn : ∀ x, st.decodeE h = some x → φ n = φ (f x)) : ExprOpsAux.RMemo φ f st (memo.insert h n) := by
  intro h' n' hn'
  rw [Std.HashMap.getElem?_insert] at hn'
  split at hn'
  · rename_i heq
    cases hn'
    have := eq_of_beq heq
    subst this
    exact hn
  · exact hm h' n' hn'

theorem ExprOpsAux.rtail {φ : Nat → Nat} {f : Expr → Nat} {st : Store} {memo' m : Std.HashMap Handle Nat} {h : Handle}
    {n r : Nat} {s s' : σ} (hm : ExprOpsAux.RMemo φ f st m)
    (hr : ∀ x, st.decodeE h = some x → φ r = φ (f x))
    (h6 : (pure ((r, m).1, (r, m).2.insert h (r, m).1) : AM σ (Nat × Std.HashMap Handle Nat)) s =
      .ok ((n, memo'), s')) :
    s' = s ∧ ExprOpsAux.RMemo φ f st memo' ∧ ∀ x, st.decodeE h = some x → φ n = φ (f x) := by
  obtain ⟨he, rfl⟩ := ExprOpsAux.pure_ok h6
  cases he
  exact ⟨rfl, hm.insert hr, hr⟩

theorem ExprOpsAux.fvarRangeGo_run : ∀ (fuel : Nat) {memo memo' : Std.HashMap Handle Nat} {s s' : σ}
    {h : Handle} {n : Nat},
    (IndCtx.store s).WF → (IndCtx.store s).ctx = [] → ExprOpsAux.RMemo rangeCut Expr.fvarRange (IndCtx.store s) memo →
    (Ind.fvarRangeGoSh memo fuel h : AM σ _) s = .ok ((n, memo'), s') →
    s' = s ∧ ExprOpsAux.RMemo rangeCut Expr.fvarRange (IndCtx.store s) memo' ∧
      ∀ x, (IndCtx.store s).decodeE h = some x → rangeCut n = rangeCut x.fvarRange
  | 0, _, _, _, _, _, _, _, _, _, hr => absurd hr (fun hc => ExprOpsAux.fail_ok hc)
  | fuel + 1, memo, memo', s, s', h, n, hwf, hctx, hm, hr => by
    rw [Ind.fvarRangeGoSh.eq_2] at hr
    cases hr0 : memo[h]? with
    | some r =>
      rw [hr0] at hr
      obtain ⟨he, rfl⟩ := ExprOpsAux.pure_ok hr
      cases he
      exact ⟨rfl, hm, hm h n hr0⟩
    | none =>
      rw [hr0] at hr
      obtain ⟨v, s2, h3, h4⟩ := ExprOpsAux.bind_ok hr
      obtain ⟨hs2, hv⟩ := ExprOpsAux.view_ok h3
      subst s2
      have hd := fun x (hx : (IndCtx.store s).decodeE h = some x) =>
        (ExprOpsAux.decodeE_view_eq hwf hv).symm.trans hx
      cases v with
      | fvar idx ty =>
        obtain ⟨p, s5, h9, h10⟩ := ExprOpsAux.bind_ok h4
        obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h9
        refine ExprOpsAux.rtail hm (fun x hx => ?_) h10
        obtain ⟨et, rfl, -⟩ := ExprOpsAux.dec_fvar hwf hv hx
        exact rangeCut_numIn hctx h idx
      | bvar i =>
        obtain ⟨p, s5, h9, h10⟩ := ExprOpsAux.bind_ok h4
        obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h9
        refine ExprOpsAux.rtail hm (fun x hx => ?_) h10
        have := hd x hx; simp [ExprOpsAux.denoteEView] at this; subst this; rfl
      | sort u =>
        obtain ⟨p, s5, h9, h10⟩ := ExprOpsAux.bind_ok h4
        obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h9
        refine ExprOpsAux.rtail hm (fun x hx => ?_) h10
        have := hd x hx; simp [ExprOpsAux.denoteEView] at this; obtain ⟨_, -, rfl⟩ := this; rfl
      | const c us =>
        obtain ⟨p, s5, h9, h10⟩ := ExprOpsAux.bind_ok h4
        obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h9
        refine ExprOpsAux.rtail hm (fun x hx => ?_) h10
        have := hd x hx; simp only [ExprOpsAux.denoteEView, opt2_eq_some] at this
        obtain ⟨_, _, -, -, rfl⟩ := this; rfl
      | natLit k =>
        obtain ⟨p, s5, h9, h10⟩ := ExprOpsAux.bind_ok h4
        obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h9
        refine ExprOpsAux.rtail hm (fun x hx => ?_) h10
        have := hd x hx; simp [ExprOpsAux.denoteEView] at this; subst this; rfl
      | strLit k =>
        obtain ⟨p, s5, h9, h10⟩ := ExprOpsAux.bind_ok h4
        obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h9
        refine ExprOpsAux.rtail hm (fun x hx => ?_) h10
        obtain ⟨_, rfl⟩ := ExprOpsAux.denoteEView_bytes (hd x hx); rfl
      | app f a =>
        obtain ⟨q1, s3, h5, h6⟩ := ExprOpsAux.bind_ok h4
        obtain ⟨rf, m1⟩ := q1
        obtain ⟨rfl, hm1, hf⟩ := ExprOpsAux.fvarRangeGo_run fuel hwf hctx hm h5
        obtain ⟨q2, s4, h7, h8⟩ := ExprOpsAux.bind_ok h6
        obtain ⟨ra, m2⟩ := q2
        obtain ⟨rfl, hm2, ha⟩ := ExprOpsAux.fvarRangeGo_run fuel hwf hctx hm1 h7
        obtain ⟨p, s5, h9, h10⟩ := ExprOpsAux.bind_ok h8
        obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h9
        refine ExprOpsAux.rtail hm2 (fun x hx => ?_) h10
        obtain ⟨ef, ea, rfl, h1', h2'⟩ := ExprOpsAux.dec_app hwf hv hx
        exact rangeCut_max (hf ef h1') (ha ea h2')
      | lam ty b =>
        obtain ⟨q1, s3, h5, h6⟩ := ExprOpsAux.bind_ok h4
        obtain ⟨rf, m1⟩ := q1
        obtain ⟨rfl, hm1, hf⟩ := ExprOpsAux.fvarRangeGo_run fuel hwf hctx hm h5
        obtain ⟨q2, s4, h7, h8⟩ := ExprOpsAux.bind_ok h6
        obtain ⟨ra, m2⟩ := q2
        obtain ⟨rfl, hm2, ha⟩ := ExprOpsAux.fvarRangeGo_run fuel hwf hctx hm1 h7
        obtain ⟨p, s5, h9, h10⟩ := ExprOpsAux.bind_ok h8
        obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h9
        refine ExprOpsAux.rtail hm2 (fun x hx => ?_) h10
        obtain ⟨ef, ea, rfl, h1', h2'⟩ := ExprOpsAux.dec_lam hwf hv hx
        exact rangeCut_max (hf ef h1') (ha ea h2')
      | forallE ty b =>
        obtain ⟨q1, s3, h5, h6⟩ := ExprOpsAux.bind_ok h4
        obtain ⟨rf, m1⟩ := q1
        obtain ⟨rfl, hm1, hf⟩ := ExprOpsAux.fvarRangeGo_run fuel hwf hctx hm h5
        obtain ⟨q2, s4, h7, h8⟩ := ExprOpsAux.bind_ok h6
        obtain ⟨ra, m2⟩ := q2
        obtain ⟨rfl, hm2, ha⟩ := ExprOpsAux.fvarRangeGo_run fuel hwf hctx hm1 h7
        obtain ⟨p, s5, h9, h10⟩ := ExprOpsAux.bind_ok h8
        obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h9
        refine ExprOpsAux.rtail hm2 (fun x hx => ?_) h10
        obtain ⟨ef, ea, rfl, h1', h2'⟩ := ExprOpsAux.dec_forallE hwf hv hx
        exact rangeCut_max (hf ef h1') (ha ea h2')
      | letE ty w b =>
        obtain ⟨q1, s3, h5, h6⟩ := ExprOpsAux.bind_ok h4
        obtain ⟨rt, m1⟩ := q1
        obtain ⟨rfl, hm1, ht⟩ := ExprOpsAux.fvarRangeGo_run fuel hwf hctx hm h5
        obtain ⟨q2, s4, h7, h8⟩ := ExprOpsAux.bind_ok h6
        obtain ⟨rv, m2⟩ := q2
        obtain ⟨rfl, hm2, hw⟩ := ExprOpsAux.fvarRangeGo_run fuel hwf hctx hm1 h7
        obtain ⟨q3, s6, h11, h12⟩ := ExprOpsAux.bind_ok h8
        obtain ⟨rb, m3⟩ := q3
        obtain ⟨rfl, hm3, hb⟩ := ExprOpsAux.fvarRangeGo_run fuel hwf hctx hm2 h11
        obtain ⟨p, s5, h9, h10⟩ := ExprOpsAux.bind_ok h12
        obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h9
        refine ExprOpsAux.rtail hm3 (fun x hx => ?_) h10
        have := hd x hx; simp only [ExprOpsAux.denoteEView, opt3_eq_some] at this
        obtain ⟨et, ew, eb, h1', h2', h3', rfl⟩ := this
        exact rangeCut_max (rangeCut_max (ht et h1') (hw ew h2')) (hb eb h3')
      | proj sn i sub =>
        obtain ⟨p, s5, h9, h10⟩ := ExprOpsAux.bind_ok h4
        obtain ⟨q, m1⟩ := p
        obtain ⟨rfl, hm1, hs⟩ := ExprOpsAux.fvarRangeGo_run fuel hwf hctx hm h9
        refine ExprOpsAux.rtail hm1 (fun x hx => ?_) h10
        have := hd x hx; simp only [ExprOpsAux.denoteEView, opt2_eq_some] at this
        obtain ⟨_, ee, -, h1', rfl⟩ := this
        exact hs ee h1'

theorem ExprOpsAux.bvarBoundGo_run : ∀ (fuel : Nat) {memo memo' : Std.HashMap Handle Nat} {s s' : σ}
    {h : Handle} {n : Nat},
    (IndCtx.store s).WF → ExprOpsAux.RMemo id Expr.bvarBound (IndCtx.store s) memo →
    (Ind.bvarBoundGoSh memo fuel h : AM σ _) s = .ok ((n, memo'), s') →
    s' = s ∧ ExprOpsAux.RMemo id Expr.bvarBound (IndCtx.store s) memo' ∧
      ∀ x, (IndCtx.store s).decodeE h = some x → n = x.bvarBound
  | 0, _, _, _, _, _, _, _, _, hr => absurd hr (fun hc => ExprOpsAux.fail_ok hc)
  | fuel + 1, memo, memo', s, s', h, n, hwf, hm, hr => by
    rw [Ind.bvarBoundGoSh.eq_2] at hr
    cases hr0 : memo[h]? with
    | some r =>
      rw [hr0] at hr
      obtain ⟨he, rfl⟩ := ExprOpsAux.pure_ok hr
      cases he
      exact ⟨rfl, hm, hm h n hr0⟩
    | none =>
      rw [hr0] at hr
      obtain ⟨v, s2, h3, h4⟩ := ExprOpsAux.bind_ok hr
      obtain ⟨hs2, hv⟩ := ExprOpsAux.view_ok h3
      subst s2
      have hd := fun x (hx : (IndCtx.store s).decodeE h = some x) =>
        (ExprOpsAux.decodeE_view_eq hwf hv).symm.trans hx
      cases v with
      | fvar idx ty =>
        obtain ⟨p, s5, h9, h10⟩ := ExprOpsAux.bind_ok h4
        obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h9
        refine ExprOpsAux.rtail hm (fun x hx => ?_) h10
        obtain ⟨et, rfl, -⟩ := ExprOpsAux.dec_fvar hwf hv hx
        rfl
      | bvar i =>
        obtain ⟨p, s5, h9, h10⟩ := ExprOpsAux.bind_ok h4
        obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h9
        refine ExprOpsAux.rtail hm (fun x hx => ?_) h10
        have := hd x hx; simp [ExprOpsAux.denoteEView] at this; subst this; rfl
      | sort u =>
        obtain ⟨p, s5, h9, h10⟩ := ExprOpsAux.bind_ok h4
        obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h9
        refine ExprOpsAux.rtail hm (fun x hx => ?_) h10
        have := hd x hx; simp [ExprOpsAux.denoteEView] at this; obtain ⟨_, -, rfl⟩ := this; rfl
      | const c us =>
        obtain ⟨p, s5, h9, h10⟩ := ExprOpsAux.bind_ok h4
        obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h9
        refine ExprOpsAux.rtail hm (fun x hx => ?_) h10
        have := hd x hx; simp only [ExprOpsAux.denoteEView, opt2_eq_some] at this
        obtain ⟨_, _, -, -, rfl⟩ := this; rfl
      | natLit k =>
        obtain ⟨p, s5, h9, h10⟩ := ExprOpsAux.bind_ok h4
        obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h9
        refine ExprOpsAux.rtail hm (fun x hx => ?_) h10
        have := hd x hx; simp [ExprOpsAux.denoteEView] at this; subst this; rfl
      | strLit k =>
        obtain ⟨p, s5, h9, h10⟩ := ExprOpsAux.bind_ok h4
        obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h9
        refine ExprOpsAux.rtail hm (fun x hx => ?_) h10
        obtain ⟨_, rfl⟩ := ExprOpsAux.denoteEView_bytes (hd x hx); rfl
      | app f a =>
        obtain ⟨q1, s3, h5, h6⟩ := ExprOpsAux.bind_ok h4
        obtain ⟨rf, m1⟩ := q1
        obtain ⟨rfl, hm1, hf⟩ := ExprOpsAux.bvarBoundGo_run fuel hwf hm h5
        obtain ⟨q2, s4, h7, h8⟩ := ExprOpsAux.bind_ok h6
        obtain ⟨ra, m2⟩ := q2
        obtain ⟨rfl, hm2, ha⟩ := ExprOpsAux.bvarBoundGo_run fuel hwf hm1 h7
        obtain ⟨p, s5, h9, h10⟩ := ExprOpsAux.bind_ok h8
        obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h9
        refine ExprOpsAux.rtail hm2 (fun x hx => ?_) h10
        obtain ⟨ef, ea, rfl, h1', h2'⟩ := ExprOpsAux.dec_app hwf hv hx
        simp only [Expr.bvarBound, hf ef h1', ha ea h2']
      | lam ty b =>
        obtain ⟨q1, s3, h5, h6⟩ := ExprOpsAux.bind_ok h4
        obtain ⟨rf, m1⟩ := q1
        obtain ⟨rfl, hm1, hf⟩ := ExprOpsAux.bvarBoundGo_run fuel hwf hm h5
        obtain ⟨q2, s4, h7, h8⟩ := ExprOpsAux.bind_ok h6
        obtain ⟨ra, m2⟩ := q2
        obtain ⟨rfl, hm2, ha⟩ := ExprOpsAux.bvarBoundGo_run fuel hwf hm1 h7
        obtain ⟨p, s5, h9, h10⟩ := ExprOpsAux.bind_ok h8
        obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h9
        refine ExprOpsAux.rtail hm2 (fun x hx => ?_) h10
        obtain ⟨ef, ea, rfl, h1', h2'⟩ := ExprOpsAux.dec_lam hwf hv hx
        simp only [Expr.bvarBound, hf ef h1', ha ea h2']
      | forallE ty b =>
        obtain ⟨q1, s3, h5, h6⟩ := ExprOpsAux.bind_ok h4
        obtain ⟨rf, m1⟩ := q1
        obtain ⟨rfl, hm1, hf⟩ := ExprOpsAux.bvarBoundGo_run fuel hwf hm h5
        obtain ⟨q2, s4, h7, h8⟩ := ExprOpsAux.bind_ok h6
        obtain ⟨ra, m2⟩ := q2
        obtain ⟨rfl, hm2, ha⟩ := ExprOpsAux.bvarBoundGo_run fuel hwf hm1 h7
        obtain ⟨p, s5, h9, h10⟩ := ExprOpsAux.bind_ok h8
        obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h9
        refine ExprOpsAux.rtail hm2 (fun x hx => ?_) h10
        obtain ⟨ef, ea, rfl, h1', h2'⟩ := ExprOpsAux.dec_forallE hwf hv hx
        simp only [Expr.bvarBound, hf ef h1', ha ea h2']
      | letE ty w b =>
        obtain ⟨q1, s3, h5, h6⟩ := ExprOpsAux.bind_ok h4
        obtain ⟨rt, m1⟩ := q1
        obtain ⟨rfl, hm1, ht⟩ := ExprOpsAux.bvarBoundGo_run fuel hwf hm h5
        obtain ⟨q2, s4, h7, h8⟩ := ExprOpsAux.bind_ok h6
        obtain ⟨rv, m2⟩ := q2
        obtain ⟨rfl, hm2, hw⟩ := ExprOpsAux.bvarBoundGo_run fuel hwf hm1 h7
        obtain ⟨q3, s6, h11, h12⟩ := ExprOpsAux.bind_ok h8
        obtain ⟨rb, m3⟩ := q3
        obtain ⟨rfl, hm3, hb⟩ := ExprOpsAux.bvarBoundGo_run fuel hwf hm2 h11
        obtain ⟨p, s5, h9, h10⟩ := ExprOpsAux.bind_ok h12
        obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h9
        refine ExprOpsAux.rtail hm3 (fun x hx => ?_) h10
        have := hd x hx; simp only [ExprOpsAux.denoteEView, opt3_eq_some] at this
        obtain ⟨et, ew, eb, h1', h2', h3', rfl⟩ := this
        simp only [Expr.bvarBound, ht et h1', hw ew h2', hb eb h3']
      | proj sn i sub =>
        obtain ⟨p, s5, h9, h10⟩ := ExprOpsAux.bind_ok h4
        obtain ⟨q, m1⟩ := p
        obtain ⟨rfl, hm1, hs⟩ := ExprOpsAux.bvarBoundGo_run fuel hwf hm h9
        refine ExprOpsAux.rtail hm1 (fun x hx => ?_) h10
        have := hd x hx; simp only [ExprOpsAux.denoteEView, opt2_eq_some] at this
        obtain ⟨_, ee, -, h1', rfl⟩ := this
        simp only [Expr.bvarBound, hs ee h1']

theorem ExprOpsAux.getStore_apply (s : σ) : (getStore : AM σ Store) s = .ok (IndCtx.store s, s) := rfl

theorem ExprOpsAux.fvarB_run {fuel : Nat} {s s' : σ} {e : Handle} {r : Nat} (hwf : (IndCtx.store s).WF) (hctx : (IndCtx.store s).ctx = [])
    (hrun : (Ind.fvarB fuel e : AM σ Nat) s = .ok (r, s')) :
    s' = s ∧ ∀ x, (IndCtx.store s).decodeE e = some x → rangeCut r = rangeCut x.fvarRange := by
  simp only [Ind.fvarB] at hrun
  obtain ⟨p, s1, h1, h2⟩ := ExprOpsAux.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h2
  obtain ⟨n, m⟩ := p
  obtain ⟨rfl, -, hn⟩ := ExprOpsAux.fvarRangeGo_run fuel hwf hctx (ExprOpsAux.RMemo.empty _ _ _) h1
  exact ⟨rfl, hn⟩

theorem ExprOpsAux.bvarB_run {fuel : Nat} {s s' : σ} {e : Handle} {r : Nat} (hwf : (IndCtx.store s).WF)
    (hrun : (Ind.bvarB fuel e : AM σ Nat) s = .ok (r, s')) :
    s' = s ∧ ∀ x, (IndCtx.store s).decodeE e = some x → r = x.bvarBound := by
  unfold Ind.bvarB at hrun
  obtain ⟨st, s1, h1, h2⟩ := ExprOpsAux.bind_ok hrun
  rw [ExprOpsAux.getStore_apply] at h1; cases h1
  revert h2
  cases hv : (IndCtx.store s).viewE? e with
  | none => intro h2; exact absurd h2 (fun hc => ExprOpsAux.fail_ok hc)
  | some w =>
    intro h2
    by_cases hsat : (IndCtx.store s).lbr e = satLbr
    · rw [ite_eq_left (by simpa using hsat)] at h2
      obtain ⟨p, s2, h3, h4⟩ := ExprOpsAux.bind_ok h2
      obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h4
      obtain ⟨n, m⟩ := p
      obtain ⟨rfl, -, hn⟩ := ExprOpsAux.bvarBoundGo_run fuel hwf (ExprOpsAux.RMemo.empty _ _ _) h3
      exact ⟨rfl, hn⟩
    · rw [ite_eq_right (by simpa using hsat)] at h2
      obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h2
      refine ⟨rfl, fun x hx => ?_⟩
      obtain ⟨hle, hex⟩ := lbr_spec hwf hx
      exact hex (Nat.lt_of_le_of_ne hle hsat)

theorem ExprOpsAux.hasFvarFast_run {fuel : Nat} {s s' : σ} {e : Handle} {r : Bool} (hwf : (IndCtx.store s).WF)
    (hrun : (Ind.hasFvarFast fuel e : AM σ Bool) s = .ok (r, s')) :
    s' = s ∧ ∀ x, (IndCtx.store s).decodeE e = some x → r = x.hasFvar := by
  unfold Ind.hasFvarFast at hrun
  obtain ⟨st, s1, h1, h2⟩ := ExprOpsAux.bind_ok hrun
  rw [ExprOpsAux.getStore_apply] at h1; cases h1
  revert h2
  cases hv : (IndCtx.store s).viewE? e with
  | none => intro h2; exact absurd h2 (fun hc => ExprOpsAux.fail_ok hc)
  | some w =>
    intro h2
    obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h2
    exact ⟨rfl, fun x hx => hasFV_spec hwf hx⟩

theorem ExprOpsAux.looseBVarsBoundedFast_run {fuel k : Nat} {s s' : σ} {e : Handle} {r : Bool}
    (hwf : (IndCtx.store s).WF)
    (hrun : (Ind.looseBVarsBoundedFast fuel k e : AM σ Bool) s = .ok (r, s')) :
    s' = s ∧ ∀ x, (IndCtx.store s).decodeE e = some x → r = x.looseBVarsBounded k := by
  unfold Ind.looseBVarsBoundedFast at hrun
  obtain ⟨n, s1, h1, h2⟩ := ExprOpsAux.bind_ok hrun
  obtain ⟨rfl, hn⟩ := ExprOpsAux.bvarB_run hwf h1
  obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h2
  refine ⟨rfl, fun x hx => ?_⟩
  rw [hn x hx]
  cases hb : Expr.looseBVarsBounded k x
  · have : ¬ x.bvarBound ≤ k := fun hc => by
      have := Expr.looseBVarsBounded_iff.2 hc; rw [hb] at this; cases this
    simp [this]
  · simp [Expr.looseBVarsBounded_iff.1 hb]

theorem ExprOpsAux.setStore_apply (s : σ) (st : Store) :
    (setStore st : AM σ Unit) s = .ok ((), IndCtx.setStore s st) := rfl

theorem ExprOpsAux.runStoreW_ok {α : Type} {f : Store → Option (α × Store)} {s s' : σ} {a : α}
    (h : (runStoreW f : AM σ α) s = .ok (a, s')) :
    ∃ st', f (IndCtx.store s) = some (a, st') ∧ s' = IndCtx.setStore s st' := by
  unfold runStoreW at h
  obtain ⟨st, s1, h1, h2⟩ := ExprOpsAux.bind_ok h
  rw [ExprOpsAux.getStore_apply] at h1; cases h1
  revert h2
  cases hf : f (IndCtx.store s) with
  | none => intro h2; exact absurd h2 (fun hc => ExprOpsAux.fail_ok hc)
  | some p =>
    obtain ⟨a', st'⟩ := p
    intro h2
    obtain ⟨u, s2, h3, h4⟩ := ExprOpsAux.bind_ok h2
    obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h4
    rw [ExprOpsAux.setStore_apply] at h3; cases h3
    exact ⟨st', rfl, rfl⟩

theorem ExprOpsAux.intern_ok {v : Node} {s s' : σ} {h : Handle}
    (hr : (intern v : AM σ Handle) s = .ok (h, s')) :
    ∃ st', (IndCtx.store s).intern v = some (h, st') ∧ s' = IndCtx.setStore s st' := by
  unfold intern at hr
  obtain ⟨st, s1, h1, h2⟩ := ExprOpsAux.bind_ok hr
  rw [ExprOpsAux.getStore_apply] at h1; cases h1
  revert h2
  cases hf : (IndCtx.store s).intern v with
  | none => intro h2; exact absurd h2 (fun hc => ExprOpsAux.fail_ok hc)
  | some p =>
    obtain ⟨a', st'⟩ := p
    intro h2
    obtain ⟨u, s2, h3, h4⟩ := ExprOpsAux.bind_ok h2
    obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h4
    rw [ExprOpsAux.setStore_apply] at h3; cases h3
    exact ⟨st', rfl, rfl⟩

theorem ExprOpsAux.mapM_get {f : Handle → Option Expr} :
    ∀ {l : List Handle} {es : List Expr}, l.mapM f = some es →
      l.length = es.length ∧ ∀ i (h1 : i < l.length) (h2 : i < es.length), f l[i] = some es[i]
  | [], es, h => by simp at h; subst h; simp
  | a :: as, es, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    obtain ⟨hl, hg⟩ := ExprOpsAux.mapM_get hys
    refine ⟨by simp [hl], fun i h1 h2 => ?_⟩
    cases i with
    | zero => simpa using hy
    | succ i => simpa using hg i (by simpa using h1) (by simpa using h2)

theorem ExprOpsAux.instLVec_rev {st : Store} {vs : Array Handle} {ws : List Expr}
    (h : ExprOps.InstLVec st vs ws) :
    vs.reverse.size = ws.length ∧
      ∀ i (h1 : i < vs.reverse.size) (h2 : i < ws.length), st.decodeE vs.reverse[i] = some ws[i] := by
  obtain ⟨hl, hg⟩ := ExprOpsAux.mapM_get h
  simp only [Array.length_toList, List.length_reverse] at hl
  refine ⟨by simp [hl], fun i h1 h2 => ?_⟩
  have h1' : i < vs.size := by simpa using h1
  have hj : vs.size - 1 - i < vs.toList.length := by simp; omega
  have hj' : vs.size - 1 - i < ws.reverse.length := by simp; omega
  have := hg (vs.size - 1 - i) hj hj'
  rw [Array.getElem_reverse]
  rw [List.getElem_reverse] at this
  simp only [Array.getElem_toList] at this
  rw [this]
  congr 2
  omega

theorem ExprOpsAux.readNameM_ok {h : Handle} {n : ConLeche.Name} {s s' : σ} {x : ConLeche.Name}
    (hd : (IndCtx.store s).decodeN h = some n)
    (hr : (Ind.readNameM h : AM σ ConLeche.Name) s = .ok (x, s')) : x = n ∧ s' = s := by
  unfold Ind.readNameM at hr
  obtain ⟨st, s1, h1, h2⟩ := ExprOpsAux.bind_ok hr
  rw [ExprOpsAux.getStore_apply] at h1; cases h1
  rw [hd] at h2
  exact ExprOpsAux.pure_ok h2

theorem ExprOpsAux.readNames_ok : ∀ {ks : List Handle} {ksv : List ConLeche.Name} {KS : List ConLeche.Name}
    {s s' : σ}, ks.mapM (IndCtx.store s).decodeN = some ksv →
    (ks.mapM Ind.readNameM : AM σ (List ConLeche.Name)) s = .ok (KS, s') → KS = ksv ∧ s' = s
  | [], ksv, KS, s, s', hd, hr => by
    simp only [List.mapM_nil] at hr hd
    obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok hr
    simp at hd; exact ⟨hd.symm, rfl⟩
  | k :: ks, ksv, KS, s, s', hd, hr => by
    simp only [List.mapM_cons] at hr
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hd
    obtain ⟨y, hy, ys, hys, rfl⟩ := hd
    obtain ⟨x, s1, h1, h2⟩ := ExprOpsAux.bind_ok hr
    obtain ⟨rfl, rfl⟩ := ExprOpsAux.readNameM_ok hy h1
    obtain ⟨xs, s2, h3, h4⟩ := ExprOpsAux.bind_ok h2
    obtain ⟨rfl, rfl⟩ := ExprOpsAux.readNames_ok hys h3
    obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok h4
    exact ⟨rfl, rfl⟩

theorem ExprOpsAux.readLevelsM_ok {h : Handle} {us : List Level} {s s' : σ} {x : List Level}
    (hd : (IndCtx.store s).decodeLs h = some us)
    (hr : (Ind.readLevelsM h : AM σ (List Level)) s = .ok (x, s')) : x = us ∧ s' = s := by
  unfold Ind.readLevelsM at hr
  obtain ⟨st, s1, h1, h2⟩ := ExprOpsAux.bind_ok hr
  rw [ExprOpsAux.getStore_apply] at h1; cases h1
  rw [hd] at h2
  exact ExprOpsAux.pure_ok h2

theorem ExprOpsAux.readExprM_ok {h : Handle} {e : Expr} {s s' : σ} {x : Expr}
    (hd : (IndCtx.store s).decodeE h = some e)
    (hr : (Ind.readExprM h : AM σ Expr) s = .ok (x, s')) : x = e ∧ s' = s := by
  unfold Ind.readExprM at hr
  obtain ⟨st, s1, h1, h2⟩ := ExprOpsAux.bind_ok hr
  rw [ExprOpsAux.getStore_apply] at h1; cases h1
  rw [hd] at h2
  exact ExprOpsAux.pure_ok h2

theorem ExprOpsAux.mapM_ext {st st' : Store} (hx : st.Ext st') :
    ∀ {l : List Handle} {es : List Expr}, l.mapM st.decodeE = some es → l.mapM st'.decodeE = some es
  | [], es, h => h
  | a :: as, es, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    exact ⟨y, decodeE_ext hx hy, ys, ExprOpsAux.mapM_ext hx hys, rfl⟩

end Aux

section AuxLaw

variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-- con-ron `ExprOps.FvarBSpec`: Theorem 1 for `fvarB`, as an assumption
(the memo conjunct vanishes; the cache/pin conjuncts are the `KOK` transport). -/
structure ExprOpsAux.FvarBSpec : Prop where
  run : ∀ (fuel : Nat) (s₁ : σ) (h : Handle), StateOK s₁ →
    ((IndCtx.store s₁).decodeE h).isSome = true →
    ⦃fun s => s = s₁⦄ Ind.fvarB fuel h
    ⦃fun r s' => IndCtx.store s' = IndCtx.store s₁ ∧
        (∀ (P env : Env) (V : EnvV), KOK P env V s₁ → KOK P env V s') ∧
        (∀ x, (IndCtx.store s₁).decodeE h = some x → rangeCut r = rangeCut x.fvarRange); ⊤⦄

theorem ExprOpsAux.grow_frame {s : σ} {st' : Store} (hok : StateOK s)
    (hg : Kept.Grows (IndCtx.store s) st') (hwf' : st'.WF) :
    StateOK (IndCtx.setStore s st') ∧ (IndCtx.store s).Ext (IndCtx.store (IndCtx.setStore s st')) ∧
    (∀ (P env : Env) (V : EnvV), KOK P env V s → KOK P env V (IndCtx.setStore s st')) := by
  have e := (hI (σ := σ)).store_set s st'
  exact ⟨⟨by rw [e]; exact hwf', by rw [e]; exact hg.ext.ctx.trans hok.ctx⟩, by rw [e]; exact hg.ext,
    fun P env V hk => (hI (σ := σ)).grow hk hg hwf'⟩

theorem ExprOpsAux.intern_step {v : Node} {s s' : σ} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hr : (intern v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s).intern v = some (h, IndCtx.store s') := by
  obtain ⟨st', hi, rfl⟩ := ExprOpsAux.intern_ok hr
  have hg := Kept.intern_grows hok.wf hk hi
  obtain ⟨hwf', -, -, -⟩ := intern_spec hok.wf hk hi
  obtain ⟨a, b, c⟩ := ExprOpsAux.grow_frame hok hg hwf'
  rw [(hI (σ := σ)).store_set]
  exact ⟨⟨a, b, c⟩, hi⟩

theorem ExprOpsAux.internName_run : ∀ (n : ConLeche.Name) {s s' : σ} {h : Handle}, StateOK s →
    (Ind.internName n : AM σ Handle) s = .ok (h, s') →
      PStep s s' ∧ (IndCtx.store s').decodeN h = some n
  | .anonymous, s, s', h, hok, hr => by
    simp only [Ind.internName] at hr
    obtain ⟨p, hi⟩ := ExprOpsAux.intern_step hok (by trivial) hr
    exact ⟨p, (mkNAnon_spec hok.wf hi).2.2⟩
  | .str pre x, s, s', h, hok, hr => by
    simp only [Ind.internName] at hr
    obtain ⟨ph, s1, h1, h2⟩ := ExprOpsAux.bind_ok hr
    obtain ⟨p1, hp⟩ := ExprOpsAux.internName_run pre hok h1
    obtain ⟨sh, s2, h3, h4⟩ := ExprOpsAux.bind_ok h2
    obtain ⟨p2, hi2⟩ := ExprOpsAux.intern_step p1.ok (by trivial) h3
    have hs := (internS_spec p1.ok.wf hi2).2.2
    have hp2 := decodeN_ext p2.ext hp
    obtain ⟨p3, hi3⟩ := ExprOpsAux.intern_step p2.ok (by simp [Store.KidsOK, hp2, hs]) h4
    exact ⟨p1.trans (p2.trans p3), (mkNStr_spec p2.ok.wf hp2 hs hi3).2.2⟩
  | .num pre k, s, s', h, hok, hr => by
    simp only [Ind.internName] at hr
    obtain ⟨ph, s1, h1, h2⟩ := ExprOpsAux.bind_ok hr
    obtain ⟨p1, hp⟩ := ExprOpsAux.internName_run pre hok h1
    obtain ⟨p2, hi2⟩ := ExprOpsAux.intern_step p1.ok (by simp [Store.KidsOK, hp]) h2
    exact ⟨p1.trans p2, (mkNNum_spec p1.ok.wf hp hi2).2.2⟩

theorem ExprOpsAux.internLevel_run : ∀ (u : Level) {s s' : σ} {h : Handle}, StateOK s →
    (Ind.internLevel u : AM σ Handle) s = .ok (h, s') →
      PStep s s' ∧ (IndCtx.store s').decodeL h = some u
  | .zero, s, s', h, hok, hr => by
    simp only [Ind.internLevel] at hr
    obtain ⟨p, hi⟩ := ExprOpsAux.intern_step hok (by trivial) hr
    exact ⟨p, (mkLZero_spec hok.wf hi).2.2⟩
  | .succ u, s, s', h, hok, hr => by
    simp only [Ind.internLevel] at hr
    obtain ⟨a, s1, h1, h2⟩ := ExprOpsAux.bind_ok hr
    obtain ⟨p1, ha⟩ := ExprOpsAux.internLevel_run u hok h1
    obtain ⟨p2, hi2⟩ := ExprOpsAux.intern_step p1.ok (by simp [Store.KidsOK, ha]) h2
    exact ⟨p1.trans p2, (mkLSucc_spec p1.ok.wf ha hi2).2.2⟩
  | .max u v, s, s', h, hok, hr => by
    simp only [Ind.internLevel] at hr
    obtain ⟨a, s1, h1, h2⟩ := ExprOpsAux.bind_ok hr
    obtain ⟨p1, ha⟩ := ExprOpsAux.internLevel_run u hok h1
    obtain ⟨b, s2, h3, h4⟩ := ExprOpsAux.bind_ok h2
    obtain ⟨p2, hb⟩ := ExprOpsAux.internLevel_run v p1.ok h3
    have ha2 := decodeL_ext p2.ext ha
    obtain ⟨p3, hi3⟩ := ExprOpsAux.intern_step p2.ok (by simp [Store.KidsOK, ha2, hb]) h4
    exact ⟨p1.trans (p2.trans p3), (mkLMax_spec p2.ok.wf ha2 hb hi3).2.2⟩
  | .imax u v, s, s', h, hok, hr => by
    simp only [Ind.internLevel] at hr
    obtain ⟨a, s1, h1, h2⟩ := ExprOpsAux.bind_ok hr
    obtain ⟨p1, ha⟩ := ExprOpsAux.internLevel_run u hok h1
    obtain ⟨b, s2, h3, h4⟩ := ExprOpsAux.bind_ok h2
    obtain ⟨p2, hb⟩ := ExprOpsAux.internLevel_run v p1.ok h3
    have ha2 := decodeL_ext p2.ext ha
    obtain ⟨p3, hi3⟩ := ExprOpsAux.intern_step p2.ok (by simp [Store.KidsOK, ha2, hb]) h4
    exact ⟨p1.trans (p2.trans p3), (mkLIMax_spec p2.ok.wf ha2 hb hi3).2.2⟩
  | .param n, s, s', h, hok, hr => by
    simp only [Ind.internLevel] at hr
    obtain ⟨a, s1, h1, h2⟩ := ExprOpsAux.bind_ok hr
    obtain ⟨p1, ha⟩ := ExprOpsAux.internName_run n hok h1
    obtain ⟨p2, hi2⟩ := ExprOpsAux.intern_step p1.ok (by simp [Store.KidsOK, ha]) h2
    exact ⟨p1.trans p2, (mkLParam_spec p1.ok.wf ha hi2).2.2⟩

theorem ExprOpsAux.internLevelList_run : ∀ (us : List Level) {s s' : σ} {hs : List Handle}, StateOK s →
    (us.mapM Ind.internLevel : AM σ (List Handle)) s = .ok (hs, s') →
      PStep s s' ∧ (IndCtx.store s').decodeLList hs = some us
  | [], s, s', hs, hok, hr => by
    simp only [List.mapM_nil] at hr
    obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok hr
    exact ⟨PStep.refl hok, rfl⟩
  | u :: us, s, s', hs, hok, hr => by
    simp only [List.mapM_cons] at hr
    obtain ⟨h1, s1, k1, z1⟩ := ExprOpsAux.bind_ok hr
    obtain ⟨p1, hu⟩ := ExprOpsAux.internLevel_run u hok k1
    obtain ⟨hs', s2, k2, z2⟩ := ExprOpsAux.bind_ok z1
    obtain ⟨p2, hus⟩ := ExprOpsAux.internLevelList_run us p1.ok k2
    obtain ⟨rfl, rfl⟩ := ExprOpsAux.pure_ok z2
    exact ⟨p1.trans p2, by simp [Store.decodeLList, decodeL_ext p2.ext hu, hus, opt2]⟩

theorem ExprOpsAux.internLevels_run {us : List Level} {s s' : σ} {h : Handle} (hok : StateOK s)
    (hr : (Ind.internLevels us : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').decodeLs h = some us := by
  unfold Ind.internLevels at hr
  obtain ⟨hs, s1, h1, h2⟩ := ExprOpsAux.bind_ok hr
  obtain ⟨p1, hl⟩ := ExprOpsAux.internLevelList_run us hok h1
  have hk : (IndCtx.store s1).KidsOK (.ls hs) := by
    have h0 := decodeLList_isSome (IndCtx.store s1) hs
    rw [hl] at h0
    exact List.all_eq_true.mp h0.symm
  obtain ⟨p2, hi2⟩ := ExprOpsAux.intern_step p1.ok hk h2
  exact ⟨p1.trans p2, (internLs_spec p1.ok.wf hl hi2).2.2⟩

theorem ExprOpsAux.instLPFast_run (fuel : Nat) (s₀ s' : σ) (ks : List Handle)
    (us : Handle) (e : Handle) (ksv : List ConLeche.Name) (usv : List Level) (r : Handle)
    (hok : StateOK s₀)
    (hks : ks.mapM (IndCtx.store s₀).decodeN = some ksv)
    (hus : (IndCtx.store s₀).decodeLs us = some usv)
    (hden : ((IndCtx.store s₀).decodeE e).isSome = true)
    (hrun : (Ind.instLPFast fuel ks us e : AM σ Handle) s₀ = .ok (r, s')) :
    StateOK s' ∧ (IndCtx.store s₀).Ext (IndCtx.store s') ∧
        (∀ (P env : Env) (V : EnvV), KOK P env V s₀ → KOK P env V s') ∧
        (∀ x, (IndCtx.store s₀).decodeE e = some x →
          (IndCtx.store s').decodeE r = some (x.instantiateLevelParams ksv usv)) := by
  unfold Ind.instLPFast at hrun
  obtain ⟨usL, s1, h1, h2⟩ := ExprOpsAux.bind_ok hrun
  have hv1 : s1 = s₀ ∧ (IndCtx.store s₀).viewLs? us = some usL := by
    simp only [viewLs, failDanglingLs, fail, getStore, bind, StateT.bind, get, getThe, MonadStateOf.get,
      StateT.get, pure, StateT.pure, Except.bind, Except.pure] at h1
    cases hv : (IndCtx.store s₀).viewLs? us with
    | none => simp only [hv] at h1; exact nomatch h1
    | some w => simp only [hv, StateT.pure] at h1; cases h1; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, hv⟩ := hv1
  obtain ⟨st', hf, rfl⟩ := ExprOpsAux.runStoreW_ok h2
  obtain ⟨E0, hE0⟩ := Option.isSome_iff_exists.1 hden
  obtain ⟨hwf', hg, hr⟩ := instLPW_spec_node hok.wf hE0 (namesDec_of_mapM hks) hus hv hf
  obtain ⟨a, b, c⟩ := ExprOpsAux.grow_frame hok hg hwf'
  refine ⟨a, b, c, fun x hx => ?_⟩
  rw [hE0] at hx; cases hx
  rw [(hI (σ := σ)).store_set, hr, Expr.instLevelParams_spec]

end AuxLaw

namespace ExprOps

/-- con-ron `ExprOps.denoteEList_length`: a denoting handle list has the length of its
denotation. -/
theorem denoteEList_length {st : Store} :
    ∀ (l : List Handle) (es : List Expr),
      l.mapM st.decodeE = some es → es.length = l.length :=
  ExprOpsAux.mapM_length

/-- con-ron `ExprOps.denoteEList_getElem?`: the `i`-th slot of a denoting handle list
denotes the `i`-th entry of its denotation. -/
theorem denoteEList_getElem? {st : Store} :
    ∀ (l : List Handle) (es : List Expr),
      l.mapM st.decodeE = some es → ∀ (i : Nat) (x : Handle),
        l[i]? = some x → ∃ y, es[i]? = some y ∧ st.decodeE x = some y :=
  ExprOpsAux.mapM_getElem?

/-- con-ron `ExprOps.denoteEList_snoc`: a handle list's denotation, extended by one at
the END. -/
theorem denoteEList_snoc {st : Store} {a : Handle} {ea : Expr}
    (ha : st.decodeE a = some ea) :
    ∀ (rs : List Handle) (xs : List Expr),
      rs.mapM st.decodeE = some xs →
        (rs ++ [a]).mapM st.decodeE = some (xs ++ [ea]) :=
  ExprOpsAux.mapM_snoc ha

/-- con-ron `ExprOps.InstLVec.ext`: the vector still denotes after the store grew. -/
theorem InstLVec.ext {st st' : Store} {vs : Array Handle} {ws : List Expr}
    (h : InstLVec st vs ws) (hx : st.Ext st') : InstLVec st' vs ws := by
  unfold InstLVec at h ⊢
  exact ExprOpsAux.mapM_ext hx h

/-- con-ron `ExprOps.denoteEView_not_forallE`: a non-`∀` view denotes a non-`∀`. -/
theorem denoteEView_not_forallE {st : Store} {v : NodeE} {e : Expr}
    {g : Handle} (h : ExprOpsAux.denoteEView st g v = some e) (hv : ∀ ty b, v ≠ .forallE ty b) :
    ∀ ty b, e ≠ .forallE ty b := by
  rintro ty b rfl
  cases v
  case strLit k => obtain ⟨_, hk⟩ := ExprOpsAux.denoteEView_bytes h; exact nomatch hk
  all_goals simp_all [ExprOpsAux.denoteEView, opt2_eq_some, opt3_eq_some, Option.map_eq_some_iff]

/-- con-ron `ExprOps.denoteEView_not_sort`: a non-`sort` view denotes a non-`sort`. -/
theorem denoteEView_not_sort {st : Store} {v : NodeE} {e : Expr}
    {g : Handle} (h : ExprOpsAux.denoteEView st g v = some e) (hv : ∀ u, v ≠ .sort u) :
    ∀ l, e ≠ .sort l := by
  rintro l rfl
  cases v
  case strLit k => obtain ⟨_, hk⟩ := ExprOpsAux.denoteEView_bytes h; exact nomatch hk
  all_goals simp_all [ExprOpsAux.denoteEView, opt2_eq_some, opt3_eq_some, Option.map_eq_some_iff]

end ExprOps

/-! ## `Core`: the length read -/

/-- con-ron `Core.viewLen_of_denoteLs`: a level-list handle that
decodes to `us` answers `us.length` (M1's `lsLen_spec`). -/
theorem Core.viewLen_of_denoteLs {st : Store} {i : Handle} {us : List Level}
    (h : st.decodeLs i = some us) : st.lsLen? i = some us.length :=
  lsLen_spec h

/-! ## `ExprOps`: the read-only walks (the state is unchanged) -/

namespace ExprOps

section ReadOnly

variable {σ : Type} [IndCtx σ]

/-- con-ron `ExprOps.getAppFn_spec`: **THEOREM 1** for `getAppFn`, read-only. -/
theorem getAppFn_spec : ∀ (fuel : Nat) (s₀ : σ) (h : Handle),
    StateOK s₀ → ((IndCtx.store s₀).decodeE h).isSome = true →
    ⦃fun s => s = s₀⦄ Ind.getAppFn fuel h
    ⦃fun r s' => s' = s₀ ∧
        (∀ x, (IndCtx.store s₀).decodeE h = some x →
          (IndCtx.store s₀).decodeE r = some (Expr.getAppFn x)); ⊤⦄ := by
  intro fuel s₀ h hok _
  exact ExprOpsAux.triple_of_run fun s r s' hs hr => by
    subst hs; exact ExprOpsAux.getAppFn_run fuel hok.wf hr

/-- con-ron `ExprOps.getAppArgs_spec`: **THEOREM 1** for `getAppArgs`, read-only,
`RelEL` the relation. -/
theorem getAppArgs_spec : ∀ (fuel : Nat) (s₀ : σ) (h : Handle),
    StateOK s₀ → ((IndCtx.store s₀).decodeE h).isSome = true →
    ⦃fun s => s = s₀⦄ Ind.getAppArgs fuel h
    ⦃fun rs s' => s' = s₀ ∧
        (∀ x, (IndCtx.store s₀).decodeE h = some x →
          rs.mapM (IndCtx.store s₀).decodeE = some (Expr.getAppArgs x)); ⊤⦄ := by
  intro fuel s₀ h hok _
  exact ExprOpsAux.triple_of_run fun s r s' hs hr => by
    subst hs; exact ExprOpsAux.getAppArgs_run fuel hok.wf hr

/-- con-ron `ExprOps.piResult_spec`: **THEOREM 1** for `piResult`, read-only. -/
theorem piResult_spec : ∀ (fuel : Nat) (s₀ : σ) (h : Handle),
    StateOK s₀ → ((IndCtx.store s₀).decodeE h).isSome = true →
    ⦃fun s => s = s₀⦄ Ind.piResult fuel h
    ⦃fun r s' => s' = s₀ ∧
        (∀ x, (IndCtx.store s₀).decodeE h = some x →
          (IndCtx.store s₀).decodeE r = some (Expr.piResult x)); ⊤⦄ := by
  intro fuel s₀ h hok _
  exact ExprOpsAux.triple_of_run fun s r s' hs hr => by
    subst hs; exact ExprOpsAux.piResult_run fuel hok.wf hr

/-- con-ron `ExprOps.fvarTypeD_spec`: **THEOREM 1** for `fvarTypeD`. -/
theorem fvarTypeD_spec (s₀ : σ) (h : Handle) (hok : StateOK s₀)
    (hden : ((IndCtx.store s₀).decodeE h).isSome = true) :
    ⦃fun s => s = s₀⦄ Ind.fvarTypeD h
    ⦃fun r s' => s' = s₀ ∧
        (∀ x, (IndCtx.store s₀).decodeE h = some x →
          (IndCtx.store s₀).decodeE r = some (Expr.fvarTypeD x)); ⊤⦄ := by
  exact ExprOpsAux.triple_of_run fun s r s' hs hr => by
    subst hs; exact ExprOpsAux.fvarTypeD_run hok.wf hr

/-- con-ron `ExprOps.stripPis_spec`: **THEOREM 1** for `stripPis`, read-only. -/
theorem stripPis_spec : ∀ (k : Nat) (s₀ : σ) (h : Handle),
    StateOK s₀ → ((IndCtx.store s₀).decodeE h).isSome = true →
    ⦃fun s => s = s₀⦄ Ind.stripPis k h
    ⦃fun r s' => s' = s₀ ∧
        RelBP (Expr.stripPis k) (IndCtx.store s₀) h (IndCtx.store s₀) r; ⊤⦄ := by
  intro k s₀ h hok _
  exact ExprOpsAux.triple_of_run fun s r s' hs hr => by
    subst hs; exact ExprOpsAux.stripPis_run k hok.wf hr

/-- con-ron `ExprOps.stripLams_spec`: **THEOREM 1** for `stripLams`. -/
theorem stripLams_spec : ∀ (k : Nat) (s₀ : σ) (h : Handle),
    StateOK s₀ → ((IndCtx.store s₀).decodeE h).isSome = true →
    ⦃fun s => s = s₀⦄ Ind.stripLams k h
    ⦃fun r s' => s' = s₀ ∧
        RelBP (Expr.stripLams k) (IndCtx.store s₀) h (IndCtx.store s₀) r; ⊤⦄ := by
  intro k s₀ h hok _
  exact ExprOpsAux.triple_of_run fun s r s' hs hr => by
    subst hs; exact ExprOpsAux.stripLams_run k hok.wf hr

end ReadOnly

/-! ## `ExprOps`: the range reads (the store is unchanged) -/

section Ranges

variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-- con-ron `ExprOps.bvarB_run`: `bvarB` in run form, both `bvarBound` and `bvarB`. -/
theorem bvarB_run {fuel : Nat} {s₀ s' : σ} {e : Handle} {r : Nat}
    (hok : StateOK s₀) (hden : ((IndCtx.store s₀).decodeE e).isSome = true)
    (hrun : (Ind.bvarB fuel e : AM σ Nat) s₀ = Except.ok (r, s')) :
    IndCtx.store s' = IndCtx.store s₀ ∧
      (∀ (P env : Env) (V : EnvV), KOK P env V s₀ → KOK P env V s') ∧
      (∀ x, (IndCtx.store s₀).decodeE e = some x → r = Expr.bvarBound x) ∧
      (∀ x, (IndCtx.store s₀).decodeE e = some x → r = Expr.bvarB x) := by
  obtain ⟨rfl, hn⟩ := ExprOpsAux.bvarB_run hok.wf hrun
  exact ⟨rfl, fun _ _ _ hk => hk, hn, fun x hx => (hn x hx).trans (Expr.bvarB_eq x).symm⟩

/-- con-ron `ExprOps.fvarB_spec`: **THEOREM 1 for `fvarB`**. -/
theorem fvarB_spec (fuel : Nat) (s₀ : σ) (e : Handle) (hok : StateOK s₀)
    (hden : ((IndCtx.store s₀).decodeE e).isSome = true) :
    ⦃fun s => s = s₀⦄ Ind.fvarB fuel e
    ⦃fun r s' => IndCtx.store s' = IndCtx.store s₀ ∧
        (∀ (P env : Env) (V : EnvV), KOK P env V s₀ → KOK P env V s') ∧
        (∀ x, (IndCtx.store s₀).decodeE e = some x → rangeCut r = rangeCut (Expr.fvarRange x)); ⊤⦄ := by
  exact ExprOpsAux.triple_of_run fun s r s' hs hr => by
    subst hs
    obtain ⟨rfl, hn⟩ := ExprOpsAux.fvarB_run hok.wf hok.ctx hr
    exact ⟨rfl, fun _ _ _ hk => hk, hn⟩

/-- con-ron `ExprOps.hasFvarFast_spec`: **THEOREM 1 for `hasFvarFast`**, at
`hasFvar`. -/
theorem hasFvarFast_spec (fuel : Nat) (s₀ : σ) (e : Handle)
    (hok : StateOK s₀) (hden : ((IndCtx.store s₀).decodeE e).isSome = true) :
    ⦃fun s => s = s₀⦄ Ind.hasFvarFast fuel e
    ⦃fun r s' => IndCtx.store s' = IndCtx.store s₀ ∧
        (∀ (P env : Env) (V : EnvV), KOK P env V s₀ → KOK P env V s') ∧
        (∀ x, (IndCtx.store s₀).decodeE e = some x → r = Expr.hasFvar x); ⊤⦄ := by
  exact ExprOpsAux.triple_of_run fun s r s' hs hr => by
    subst hs
    obtain ⟨rfl, hn⟩ := ExprOpsAux.hasFvarFast_run hok.wf hr
    exact ⟨rfl, fun _ _ _ hk => hk, hn⟩

/-- con-ron `ExprOps.looseBVarsBoundedFast_spec`: **THEOREM 1 for
`looseBVarsBoundedFast`**, at `looseBVarsBounded`. -/
theorem looseBVarsBoundedFast_spec (fuel k : Nat) (s₀ : σ) (e : Handle)
    (hok : StateOK s₀) (hden : ((IndCtx.store s₀).decodeE e).isSome = true) :
    ⦃fun s => s = s₀⦄ Ind.looseBVarsBoundedFast fuel k e
    ⦃fun r s' => IndCtx.store s' = IndCtx.store s₀ ∧
        (∀ (P env : Env) (V : EnvV), KOK P env V s₀ → KOK P env V s') ∧
        (∀ x, (IndCtx.store s₀).decodeE e = some x → r = Expr.looseBVarsBounded k x); ⊤⦄ := by
  exact ExprOpsAux.triple_of_run fun s r s' hs hr => by
    subst hs
    obtain ⟨rfl, hn⟩ := ExprOpsAux.looseBVarsBoundedFast_run hok.wf hr
    exact ⟨rfl, fun _ _ _ hk => hk, hn⟩

end Ranges

end ExprOps

/-! ## `Core.fvarBSpec` -/

section FvarBSpec

variable {σ : Type} [IndCtx σ] [IndLaw σ]

theorem Core.fvarBSpec : ExprOpsAux.FvarBSpec (σ := σ) where
  run := fun fuel s₁ h hok hden => ExprOps.fvarB_spec fuel s₁ h hok hden

end FvarBSpec

/-! ## `ExprOps`: the substitution walks (the store grows) -/

namespace ExprOps

section Subst

variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-- con-ron `ExprOps.instantiate1Fast_run`: **THEOREM 1 for `instantiate1`, at the
entry point, as a run** (M3a's `inst1W`, `inst1W_spec`). -/
theorem instantiate1Fast_run {fuel : Nat} {s₀ s' : σ} {e v r : Handle}
    {d : Nat} {ve : Expr} (hok : StateOK s₀)
    (hv : (IndCtx.store s₀).decodeE v = some ve)
    (hden : ((IndCtx.store s₀).decodeE e).isSome = true)
    (hrun : (Ind.instantiate1Fast fuel e v d : AM σ Handle) s₀ = Except.ok (r, s')) :
    StateOK s' ∧ (IndCtx.store s₀).Ext (IndCtx.store s') ∧
      (∀ (P env : Env) (V : EnvV), KOK P env V s₀ → KOK P env V s') ∧
      Inst1At ve d (IndCtx.store s₀) e (IndCtx.store s') r := by
  unfold Ind.instantiate1Fast at hrun
  obtain ⟨st', hw, rfl⟩ := ExprOpsAux.runStoreW_ok hrun
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hden
  obtain ⟨hwf', hg, hr⟩ := inst1W_spec hok.wf hE hv hw
  obtain ⟨a, b, c⟩ := ExprOpsAux.grow_frame hok hg hwf'
  refine ⟨a, b, c, fun x hx => ?_⟩
  rw [hE] at hx; cases hx
  rw [(hI (σ := σ)).store_set]; exact hr

/-- con-ron `ExprOps.instantiate1Fast_runS`: the same with the scratch flag framed
(no scratch tier here: the same statement as `instantiate1Fast_run`). -/
theorem instantiate1Fast_runS {fuel : Nat} {s₀ s' : σ} {e v r : Handle}
    {d : Nat} {ve : Expr} (hok : StateOK s₀)
    (hv : (IndCtx.store s₀).decodeE v = some ve)
    (hden : ((IndCtx.store s₀).decodeE e).isSome = true)
    (hrun : (Ind.instantiate1Fast fuel e v d : AM σ Handle) s₀ = Except.ok (r, s')) :
    StateOK s' ∧ (IndCtx.store s₀).Ext (IndCtx.store s') ∧
      (∀ (P env : Env) (V : EnvV), KOK P env V s₀ → KOK P env V s') ∧
      Inst1At ve d (IndCtx.store s₀) e (IndCtx.store s') r :=
  instantiate1Fast_run hok hv hden hrun

/-- con-ron `ExprOps.liftLooseBVarsFast_spec`: **THEOREM 1 for `liftLooseBVars`, at
the entry point** (M3a's `liftLBW`). -/
theorem liftLooseBVarsFast_spec (fuel amount c : Nat) (s₀ : σ) (e : Handle)
    (hok : StateOK s₀) (hden : ((IndCtx.store s₀).decodeE e).isSome = true) :
    ⦃fun s => s = s₀⦄ Ind.liftLooseBVarsFast fuel amount c e
    ⦃fun r s' => StateOK s' ∧ (IndCtx.store s₀).Ext (IndCtx.store s') ∧
        (∀ (P env : Env) (V : EnvV), KOK P env V s₀ → KOK P env V s') ∧
        LiftAt amount c (IndCtx.store s₀) e (IndCtx.store s') r; ⊤⦄ := by
  exact ExprOpsAux.triple_of_run fun s r s' hs hrun => by
    subst hs
    unfold Ind.liftLooseBVarsFast at hrun
    obtain ⟨st', hw, rfl⟩ := ExprOpsAux.runStoreW_ok hrun
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hden
    obtain ⟨hwf', hg, hr⟩ := liftLBW_spec hok.wf hE hw
    obtain ⟨a, b, c⟩ := ExprOpsAux.grow_frame hok hg hwf'
    refine ⟨a, b, c, fun x hx => ?_⟩
    rw [hE] at hx; cases hx
    rw [(hI (σ := σ)).store_set]; exact hr

/-- con-ron `ExprOps.instantiateLiftFast_run`: **THEOREM 1 for `instantiateLift`, as a
run** (M3a's `instLiftW` at `vs.reverse`). -/
theorem instantiateLiftFast_run {fuel : Nat} {s₀ s' : σ} {e r : Handle} {vs : Array Handle}
    {d : Nat} {ws : List Expr} (hok : StateOK s₀)
    (hv : InstLVec (IndCtx.store s₀) vs ws)
    (hden : ((IndCtx.store s₀).decodeE e).isSome = true)
    (hrun : (Ind.instantiateLiftFast fuel e vs d : AM σ Handle) s₀ = Except.ok (r, s')) :
    StateOK s' ∧ (IndCtx.store s₀).Ext (IndCtx.store s') ∧
      (∀ (P env : Env) (V : EnvV), KOK P env V s₀ → KOK P env V s') ∧
      InstLiftAt ws d (IndCtx.store s₀) e (IndCtx.store s') r := by
  unfold Ind.instantiateLiftFast at hrun
  obtain ⟨st', hw, rfl⟩ := ExprOpsAux.runStoreW_ok hrun
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hden
  obtain ⟨hwf', hg, hr⟩ := instLiftW_spec hok.wf hE (ExprOpsAux.instLVec_rev hv) hw
  obtain ⟨a, b, c⟩ := ExprOpsAux.grow_frame hok hg hwf'
  refine ⟨a, b, c, fun x hx => ?_⟩
  rw [hE] at hx; cases hx
  rw [(hI (σ := σ)).store_set]; exact hr

/-- con-ron `ExprOps.instantiateListFast_run`: **THEOREM 1 for `instantiateList`, as a
run** (Shim's `instantiateListFastSh`: M3a's `instListW` at `vs.reverse`). -/
theorem instantiateListFast_run {fuel : Nat} {s₀ s' : σ} {e r : Handle}
    {vs : Array Handle} {d : Nat} {ws : List Expr} (hok : StateOK s₀)
    (hvec : InstLVec (IndCtx.store s₀) vs ws)
    (hden : ((IndCtx.store s₀).decodeE e).isSome = true)
    (hrun : (Ind.instantiateListFastSh fuel e vs d : AM σ Handle) s₀ = Except.ok (r, s')) :
    StateOK s' ∧ (IndCtx.store s₀).Ext (IndCtx.store s') ∧
      (∀ (P env : Env) (V : EnvV), KOK P env V s₀ → KOK P env V s') ∧
      InstLAt ws d (IndCtx.store s₀) e (IndCtx.store s') r := by
  unfold Ind.instantiateListFastSh at hrun
  obtain ⟨st', hw, rfl⟩ := ExprOpsAux.runStoreW_ok hrun
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hden
  obtain ⟨hsz, hel⟩ := ExprOpsAux.instLVec_rev hvec
  have ha : ArgsDec (IndCtx.store s₀) vs.reverse ws.toArray :=
    ⟨by simpa using hsz, fun i h h' => by simpa using hel i h (by simpa using h')⟩
  obtain ⟨hwf', hg, hr⟩ := instListW_spec hok.wf hE ha hw
  obtain ⟨a, b, c⟩ := ExprOpsAux.grow_frame hok hg hwf'
  refine ⟨a, b, c, fun x hx => ?_⟩
  rw [hE] at hx; cases hx
  rw [(hI (σ := σ)).store_set]; simpa using hr

set_option linter.unusedVariables false in
theorem abstract1Fast_spec (hfv : ExprOpsAux.FvarBSpec (σ := σ)) (fuel : Nat) (s₀ : σ)
    (e : Handle) (d k : Nat)
    (hok : StateOK s₀) (hden : ((IndCtx.store s₀).decodeE e).isSome = true) :
    ⦃fun s => s = s₀⦄ Ind.abstract1Fast fuel e d k
    ⦃fun r s' => StateOK s' ∧ (IndCtx.store s₀).Ext (IndCtx.store s') ∧
        (∀ (P env : Env) (V : EnvV), KOK P env V s₀ → KOK P env V s') ∧
        (∀ x, (IndCtx.store s₀).decodeE e = some x →
          (IndCtx.store s').decodeE r = some (Expr.abstract1 x d k)); ⊤⦄ := by
  exact ExprOpsAux.triple_of_run fun s r s' hs hrun => by
    subst hs
    unfold Ind.abstract1Fast at hrun
    obtain ⟨st', hw, rfl⟩ := ExprOpsAux.runStoreW_ok hrun
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hden
    obtain ⟨hwf', hg, hr⟩ := abs1W_spec hok.ctx hok.wf hE hw
    obtain ⟨a, b, c⟩ := ExprOpsAux.grow_frame hok hg hwf'
    refine ⟨a, b, c, fun x hx => ?_⟩
    rw [hE] at hx; cases hx
    rw [(hI (σ := σ)).store_set]; exact hr

set_option linter.unusedVariables false in
/-- con-ron `ExprOps.abstractRangeFast_spec`: **THEOREM 1 for `abstractRange`, at the
entry point** (M3a's `absRangeW`). -/
theorem abstractRangeFast_spec (hfv : ExprOpsAux.FvarBSpec (σ := σ)) (fuel : Nat) (s₀ : σ)
    (e : Handle) (d k c : Nat) (hok : StateOK s₀)
    (hden : ((IndCtx.store s₀).decodeE e).isSome = true) :
    ⦃fun s => s = s₀⦄ Ind.abstractRangeFast fuel e d k c
    ⦃fun r s' => StateOK s' ∧ (IndCtx.store s₀).Ext (IndCtx.store s') ∧
        (∀ (P env : Env) (V : EnvV), KOK P env V s₀ → KOK P env V s') ∧
        (∀ x, (IndCtx.store s₀).decodeE e = some x →
          (IndCtx.store s').decodeE r = some (Expr.abstractRange x d k c)); ⊤⦄ := by
  exact ExprOpsAux.triple_of_run fun s r s' hs hrun => by
    subst hs
    unfold Ind.abstractRangeFast at hrun
    obtain ⟨st', hw, rfl⟩ := ExprOpsAux.runStoreW_ok hrun
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hden
    obtain ⟨hwf', hg, hr⟩ := absRangeW_spec hok.ctx hok.wf hE hw
    obtain ⟨a, b, c⟩ := ExprOpsAux.grow_frame hok hg hwf'
    refine ⟨a, b, c, fun x hx => ?_⟩
    rw [hE] at hx; cases hx
    rw [(hI (σ := σ)).store_set]; exact hr

/-- con-ron `ExprOps.instLPFast_spec`: **THEOREM 1 for `instantiateLevelParams`, at
the entry point** (Shim's reference walk: read back, con-leche's function, interned). The three read-back
cache hypotheses and the post's cache clauses vanish. -/
theorem instLPFast_spec (fuel : Nat) (s₀ : σ) (ks : List Handle)
    (us : Handle) (e : Handle) (ksv : List ConLeche.Name) (usv : List Level)
    (hok : StateOK s₀)
    (hks : ks.mapM (IndCtx.store s₀).decodeN = some ksv)
    (hus : (IndCtx.store s₀).decodeLs us = some usv)
    (hden : ((IndCtx.store s₀).decodeE e).isSome = true) :
    ⦃fun s => s = s₀⦄ Ind.instLPFast fuel ks us e
    ⦃fun r s' => StateOK s' ∧ (IndCtx.store s₀).Ext (IndCtx.store s') ∧
        (∀ (P env : Env) (V : EnvV), KOK P env V s₀ → KOK P env V s') ∧
        (∀ x, (IndCtx.store s₀).decodeE e = some x →
          (IndCtx.store s').decodeE r = some (x.instantiateLevelParams ksv usv)); ⊤⦄ := by
  exact ExprOpsAux.triple_of_run fun s r s' hs hrun => by
    subst hs
    exact ExprOpsAux.instLPFast_run fuel s s' ks us e ksv usv r hok hks hus hden hrun

end Subst

end ExprOps

end ConLecheX86.Link.Ind.Facts
