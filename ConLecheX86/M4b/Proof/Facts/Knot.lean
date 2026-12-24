-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module
public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Shim
public import ConLecheX86.M3k.EnvGrow
public import Std.WP
public import ConLecheX86.M4b.Proof.Facts.Env

@[expose] public section

namespace ConLecheX86.Link.Ind.Facts

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind Std.WP
open scoped Lean.Order

section Knot

variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-! ## Triples at a pinned state are statements about runs -/

/-- con-ron `AM.of_run`, for the knot's own use (the Decode group has `AM.of_run`). -/
theorem KnotAux.of_run {α : Type} {prog : AM σ α} {s s' : σ} {a : α}
    {P : σ → Prop} {Q : α → σ → Prop}
    (hp : P s) (h : prog s = .ok (a, s'))
    (hwp : ⦃fun s => P s⦄ prog ⦃fun r s'' => Q r s''; ⊤⦄) : Q a s' := by
  have hs := hwp.le_wp s hp
  rw [StateT.wp_apply_eq, StateT.run, h, Except.wp_apply_eq, Lean.Order.pushExcept_ok] at hs
  exact hs

/-- con-ron `AM.triple_of_run`: a triple from a statement about every accepting run. -/
theorem KnotAux.triple_of_run {α : Type} {prog : AM σ α} {P : σ → Prop} {Q : α → σ → Prop}
    (h : ∀ (s : σ) (a : α) (s' : σ), P s → prog s = .ok (a, s') → Q a s') :
    ⦃fun s => P s⦄ prog ⦃fun r s'' => Q r s''; ⊤⦄ := by
  refine ⟨fun s hp => ?_⟩
  rw [StateT.wp_apply_eq, StateT.run, Except.wp_apply_eq]
  cases hc : prog s with
  | ok r => obtain ⟨v, s'⟩ := r; exact h s v s' hp hc
  | error e =>
    rw [Lean.Order.pushExcept_error, Lean.Order.top_apply, Lean.Order.top_prop_eq]; trivial

/-! ## The answer relations -/

/-- con-ron `Core.SimE`: the answer handle decodes to a well-scoped `v` that the pure operation returns. -/
def Core.SimE (op : Nat → Expr → CheckM Expr) (d : Nat) (e : Expr) (st' : Store) (r : Handle) : Prop :=
  ∃ v, st'.decodeE r = some v ∧ Expr.WScoped d v ∧ op d e = .ok v

/-- con-ron `Core.SimV`: the `Bool` answer is the pure operation's. -/
def Core.SimV (op : Nat → Expr → Expr → CheckM Bool) (d : Nat) (a b : Expr) (x : Bool) : Prop :=
  op d a b = .ok x

/-- con-ron `SimL`: the level answer decodes to the pure operation's. -/
def SimL (op : Nat → Expr → CheckM Level) (d : Nat) (e : Expr) (st' : Store) (r : Handle) : Prop :=
  ∃ u, st'.decodeL r = some u ∧ op d e = .ok u

/-! ## The knot statement (con-ron `Core.KnotSpec`), its three slots the tier reads -/

structure Core.KnotSpec (eager : Bool) (env : Env) (fe : EnvV) (f : Nat) : Prop where
  whnf : ∀ {P : Env} (s₀ : σ) (d : Nat) (i : Handle) (e : Expr),
    CheckOK P env fe s₀ → (IndCtx.store s₀).decodeE i = some e → Expr.WScoped d e →
    ⦃fun s => s = s₀⦄ Ind.whnf .verified fe f d i
    ⦃fun r s' => CheckOK P env fe s' ∧ (IndCtx.store s₀).Ext (IndCtx.store s') ∧
        Core.SimE (ConLeche.whnf .verified false env) d e (IndCtx.store s') r; ⊤⦄
  infer : ∀ {P : Env} (s₀ : σ) (d : Nat) (i : Handle) (e : Expr),
    CheckOK P env fe s₀ → (IndCtx.store s₀).decodeE i = some e → Expr.WScoped d e →
    ⦃fun s => s = s₀⦄ Ind.inferTypeCore .verified fe f d i
    ⦃fun r s' => CheckOK P env fe s' ∧ (IndCtx.store s₀).Ext (IndCtx.store s') ∧
        Core.SimE (ConLeche.inferTypeCore .verified false env) d e (IndCtx.store s') r; ⊤⦄
  defeq : ∀ {P : Env} (s₀ : σ) (d : Nat) (a b : Handle) (ea eb : Expr),
    CheckOK P env fe s₀ → (IndCtx.store s₀).decodeE a = some ea →
    (IndCtx.store s₀).decodeE b = some eb → Expr.WScoped d ea → Expr.WScoped d eb →
    ⦃fun s => s = s₀⦄ Ind.isDefEqCore .verified fe f d a b
    ⦃fun x s' => CheckOK P env fe s' ∧ (IndCtx.store s₀).Ext (IndCtx.store s') ∧
        Core.SimV (ConLeche.isDefEqCore .verified false env) d ea eb x; ⊤⦄

/-- con-ron `EnsureSortSpec env fe f`: the seventh entry point. -/
def EnsureSortSpec (env : Env) (fe : EnvV) (f : Nat) : Prop :=
  ∀ {P : Env} (s₀ : σ) (d : Nat) (i : Handle) (e : Expr),
    CheckOK P env fe s₀ → (IndCtx.store s₀).decodeE i = some e → Expr.WScoped d e →
    ⦃fun s => s = s₀⦄ Ind.ensureSortCore .verified fe f d i
    ⦃fun r s' => CheckOK P env fe s' ∧ (IndCtx.store s₀).Ext (IndCtx.store s') ∧
        SimL (ConLeche.ensureSortCore .verified false env) d e (IndCtx.store s') r; ⊤⦄

/-- con-ron `CoreSpec f`: the core tier's theorem as the tier's hypothesis, at every
well-formed environment and view. -/
structure CoreSpec (f : Nat) : Prop where
  knot : ∀ (env : Env) (fe : EnvV), EnvWF env → Core.KnotSpec (σ := σ) false env fe f
  sort : ∀ (env : Env) (fe : EnvV), EnvWF env → EnsureSortSpec (σ := σ) env fe f

/-! ## Discharged from the law -/

/-- A core step's frame from the law's post: `KOK` at the same view, the store grew, the prefix unchanged. -/
theorem KnotAux.check_of {P env : Env} {fe : EnvV} {s s' : σ} (hok : CheckOK P env fe s)
    (hk' : KOK P env fe s') : CheckOK P env fe s' :=
  ⟨⟨(hI (σ := σ)).wf hk', (hI (σ := σ)).ctx hk'⟩, hk', hok.ext⟩

theorem Core.KnotSpec.of_law {eager : Bool} {env : Env} {fe : EnvV} {f : Nat} (henv : EnvWF env) :
    Core.KnotSpec (σ := σ) eager env fe f where
  whnf := fun s₀ d i e hok he hw => KnotAux.triple_of_run fun s r s' hs hr => by
    subst hs
    obtain ⟨hk', hx, v, hv, hwv, hp⟩ := (hI (σ := σ)).whnf henv hok.kok he hw hr
    exact ⟨KnotAux.check_of hok hk', hx, v, hv, hwv, hp⟩
  infer := fun s₀ d i e hok he hw => KnotAux.triple_of_run fun s r s' hs hr => by
    subst hs
    obtain ⟨hk', hx, v, hv, hwv, hp⟩ := (hI (σ := σ)).infer henv hok.kok he hw hr
    exact ⟨KnotAux.check_of hok hk', hx, v, hv, hwv, hp⟩
  defeq := fun s₀ d a b ea eb hok ha hb hwa hwb => KnotAux.triple_of_run fun s x s' hs hr => by
    subst hs
    obtain ⟨hk', hx, hp⟩ := (hI (σ := σ)).defeq henv hok.kok ha hb hwa hwb hr
    exact ⟨KnotAux.check_of hok hk', hx, hp⟩

theorem EnsureSortSpec.of_law {env : Env} {fe : EnvV} {f : Nat} (henv : EnvWF env) :
    EnsureSortSpec (σ := σ) env fe f :=
  fun s₀ d i e hok he hw => KnotAux.triple_of_run fun s r s' hs hr => by
    subst hs
    obtain ⟨hk', hx, u, hu, hp⟩ := (hI (σ := σ)).ensureSort henv hok.kok he hw hr
    exact ⟨KnotAux.check_of hok hk', hx, u, hu, hp⟩

/-- con-ron `CoreSpec.of_core`: **`CoreSpec` with nothing left to supply**: both
fields from the law. -/
theorem CoreSpec.of_core {f : Nat} : CoreSpec (σ := σ) f :=
  ⟨fun _ _ henv => Core.KnotSpec.of_law henv, fun _ _ henv => EnsureSortSpec.of_law henv⟩

/-! ## The knot's entry points in run form -/

variable {P env : Env} {fe : EnvV}

/-- con-ron `whnf_crun`: the knot's `whnf` in run form, its answer an `FOk` of `pureOps`'s. -/
theorem whnf_crun (hk : CoreSpec (σ := σ) Ind.checkFuel) (henv : EnvWF env)
    {s s' : σ} {d : Nat} {e r : Handle} {eP : Expr}
    (hok : CheckOK P env fe s) (he : (IndCtx.store s).decodeE e = some eP)
    (hw : Expr.WScoped d eP)
    (hrun : Ind.whnf .verified fe Ind.checkFuel d e s = .ok (r, s')) :
    CoreStep P env fe s s' ∧ ∃ w, (IndCtx.store s').decodeE r = some w ∧ Expr.WScoped d w ∧
      FOk ((pureOps .verified).whnf env d eP) w := by
  obtain ⟨h1, h2, v, hv, hwv, hF⟩ := KnotAux.of_run (P := fun u => u = s)
    (Q := fun r u => CheckOK P env fe u ∧ (IndCtx.store s).Ext (IndCtx.store u) ∧
      Core.SimE (ConLeche.whnf .verified false env) d eP (IndCtx.store u) r)
    rfl hrun ((hk.knot env fe henv).whnf s d e eP hok he hw)
  exact ⟨⟨h1, h2⟩, v, hv, hwv, hF⟩

/-- con-ron `infer_crun`. -/
theorem infer_crun (hk : CoreSpec (σ := σ) Ind.checkFuel) (henv : EnvWF env)
    {s s' : σ} {d : Nat} {e r : Handle} {eP : Expr}
    (hok : CheckOK P env fe s) (he : (IndCtx.store s).decodeE e = some eP)
    (hw : Expr.WScoped d eP)
    (hrun : Ind.inferTypeCore .verified fe Ind.checkFuel d e s = .ok (r, s')) :
    CoreStep P env fe s s' ∧ ∃ w, (IndCtx.store s').decodeE r = some w ∧ Expr.WScoped d w ∧
      FOk ((pureOps .verified).inferType env d eP) w := by
  obtain ⟨h1, h2, v, hv, hwv, hF⟩ := KnotAux.of_run (P := fun u => u = s)
    (Q := fun r u => CheckOK P env fe u ∧ (IndCtx.store s).Ext (IndCtx.store u) ∧
      Core.SimE (ConLeche.inferTypeCore .verified false env) d eP (IndCtx.store u) r)
    rfl hrun ((hk.knot env fe henv).infer s d e eP hok he hw)
  exact ⟨⟨h1, h2⟩, v, hv, hwv, hF⟩

/-- con-ron `ensureSort_crun`. -/
theorem ensureSort_crun (hk : CoreSpec (σ := σ) Ind.checkFuel) (henv : EnvWF env)
    {s s' : σ} {d : Nat} {e r : Handle} {eP : Expr}
    (hok : CheckOK P env fe s) (he : (IndCtx.store s).decodeE e = some eP)
    (hw : Expr.WScoped d eP)
    (hrun : Ind.ensureSortCore .verified fe Ind.checkFuel d e s = .ok (r, s')) :
    CoreStep P env fe s s' ∧ ∃ u, (IndCtx.store s').decodeL r = some u ∧
      FOk ((pureOps .verified).ensureSort env d eP) u := by
  obtain ⟨h1, h2, u, hu, hF⟩ := KnotAux.of_run (P := fun u => u = s)
    (Q := fun r u => CheckOK P env fe u ∧ (IndCtx.store s).Ext (IndCtx.store u) ∧
      SimL (ConLeche.ensureSortCore .verified false env) d eP (IndCtx.store u) r)
    rfl hrun (hk.sort env fe henv s d e eP hok he hw)
  exact ⟨⟨h1, h2⟩, u, hu, hF⟩

/-- con-ron `defeq_crun`: **a knot defeq, in run form** (con-ron's first argument, the knot statement). -/
theorem defeq_crun (hknot : Core.KnotSpec (σ := σ) false env fe Ind.checkFuel) {s₀ s' : σ} {d : Nat}
    {a b : Handle} {aP bP : Expr} {r : Bool} (hok : CheckOK P env fe s₀)
    (ha : (IndCtx.store s₀).decodeE a = some aP) (hb : (IndCtx.store s₀).decodeE b = some bP)
    (hwa : Expr.WScoped d aP) (hwb : Expr.WScoped d bP)
    (hrun : Ind.isDefEqCore .verified fe Ind.checkFuel d a b s₀ = .ok (r, s')) :
    CoreStep P env fe s₀ s' ∧ FOk ((pureOps .verified).isDefEq env d aP bP) r := by
  obtain ⟨h1, h2, hF⟩ := KnotAux.of_run (P := fun u => u = s₀)
    (Q := fun x u => CheckOK P env fe u ∧ (IndCtx.store s₀).Ext (IndCtx.store u) ∧
      Core.SimV (ConLeche.isDefEqCore .verified false env) d aP bP x)
    rfl hrun (hknot.defeq s₀ d a b aP bP hok ha hb hwa hwb)
  exact ⟨⟨h1, h2⟩, hF⟩

/-- con-ron `lvlEq?_crun`: `lvlEq?` at the core grade: the verdict is `Level.isEquiv` of the decodes. -/
theorem lvlEq?_crun {s s' : σ} {u v : Handle} {uP vP : Level} {r : Option Bool}
    (hok : CheckOK P env fe s)
    (hu : (IndCtx.store s).decodeL u = some uP) (hv : (IndCtx.store s).decodeL v = some vP)
    (hrun : Ind.lvlEq? u v s = .ok (r, s')) :
    CoreStep P env fe s s' ∧ r = some (Level.isEquiv uP vP) := by
  obtain ⟨hk', hx, hr⟩ := (hI (σ := σ)).isEquivL hok.kok hu hv hrun
  exact ⟨⟨KnotAux.check_of hok hk', hx⟩, hr⟩

set_option linter.unusedVariables false in
/-- con-ron `checkConstantVal_bridge`: M4a's constant check at the view, in run form
(the law's `ccv` clause). -/
theorem checkConstantVal_bridge {cv : CValH} {c : ConstantVal} {s s' : σ}
    (hk : CoreSpec (σ := σ) Ind.checkFuel)
    (hck0 : CheckOK P env fe s) (henv : EnvWF env)
    (hcv : (IndCtx.store s).decCV cv = some c) {allowOp allowReduce allowSorry : Bool}
    (hrun : Ind.checkConstantVal .verified fe cv allowOp allowReduce allowSorry s = .ok ((), s')) :
    CoreStep P env fe s s' ∧
      ConLeche.checkConstantVal (ConLeche.pureOps .verified) env c allowOp allowReduce
        allowSorry = .ok () ∧ resolves env c.type = true := by
  obtain ⟨hk', hx, hp⟩ := (hI (σ := σ)).ccv henv hck0.kok hcv hrun
  exact ⟨⟨KnotAux.check_of hck0 hk', hx⟩, hp⟩

end Knot

/-! ## The view's invariant across a core step at another view -/

/-- **`EnvOKV` at another view after the store grew**: overlay names are old handles (a new handle decodes to a
name no old handle has, `decodeN_inj`), so the lookup of a new handle falls to the table, where the base's
`EnvOK` at both stores agrees with `P`. No equality of the declaration words is needed. -/
theorem EnvOKV.transport {st st' : Store} {V : EnvV} {env P : Env} (h : EnvOKV st V env)
    (_hb : EnvOK st V.base P) (hb' : EnvOK st' V.base P) (_hwf : st.WF) (hwf' : st'.WF)
    (hx : Store.Ext st st') : EnvOKV st' V env :=
  EnvAux.transport h hb' hwf' hx

end ConLecheX86.Link.Ind.Facts
