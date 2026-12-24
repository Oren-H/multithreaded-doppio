module

public import ConLecheX86.M3k.OpenKeep
public import ConLecheX86.M3c.Defeq
public import ConLecheX86.M3k.Spec
public import ConLecheX86.M2.ResOK
public import ConLecheX86.M4a.NamesLink
public import ConLecheX86.M3b.Runs
public import ConLecheX86.M3k.Grow
public import ConLecheX86.M3a.IotaLinkShared
public import ConLecheX86.M3a.RMLink

@[expose] public section

namespace ConLecheX86.Link.M3c

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link Std.WP
open scoped Lean.Order

/-! ## The frame and the answer relations -/

/-- **The step frame**: from the state `s₀` (satisfying `KOKL`), a run that returns keeps `KOKL`, grows the
store, and `Q` holds of its answer at the final store. A `Stop` claims nothing. `KOKL` extends `KOK` with
`lok`, so every `KOK` field reads the same here and `.toKOK` gives the plain record. -/
def Step (P env : Env) (fe : EnvV) {β : Type} (s₀ : RState) (c : RM β) (Q : β → Store → Prop) :
    Prop :=
  ⦃fun s => s = s₀⦄ c ⦃fun r s' => KOKL P env fe s' ∧ s₀.store.Ext s'.store ∧ Q r s'.store; ⊤⦄

/-- An optional handle denotes con-leche's optional term, well scoped at `d` (con-leche `OptWS`). -/
def OptSim (d : Nat) (st : Store) : Option H → Option Expr → Prop
  | none, o => o = none
  | some h, o => ∃ v, st.decodeE h = some v ∧ o = some v ∧ Expr.WScoped d v

/-- A lazy-delta step on handles denotes con-leche's, its pair well scoped (con-leche `StepPairWS`). -/
def DeltaSim (d : Nat) (st : Store) : DeltaStepH → DeltaStep → Prop
  | .cont a b, v => ∃ A B, st.decodeE a = some A ∧ st.decodeE b = some B ∧ v = .cont A B ∧
      Expr.WScoped d A ∧ Expr.WScoped d B
  | .eq, v => v = .eq
  | .diff, v => v = .diff
  | .unknown, v => v = .unknown

/-- A lazy-delta result on handles denotes con-leche's (con-leche `LazyPairWS`). -/
def LazySim (d : Nat) (st : Store) : LazyResH → LazyRes → Prop
  | .verdict x, v => v = .verdict x
  | .unknown a b, v => ∃ A B, st.decodeE a = some A ∧ st.decodeE b = some B ∧ v = .unknown A B ∧
      Expr.WScoped d A ∧ Expr.WScoped d B

/-- con-leche's pure knot record at the verified mode (the `r` of every pure twin). -/
abbrev R (eager : Bool) (env : Env) : CoreFns := pureFns .verified eager env

/-! ## The run form -/

variable {P env : Env} {fe : EnvV}

/-- A `Step` is a statement about the successful runs from `s₀`. -/
theorem step_iff_run {β : Type} {s₀ : RState} {c : RM β} {Q : β → Store → Prop} :
    Step P env fe s₀ c Q ↔
      ∀ r s', c s₀ = .ok (r, s') → KOKL P env fe s' ∧ s₀.store.Ext s'.store ∧ Q r s'.store :=
  triple_iff_run

theorem step_of_runs {β : Type} {s₀ : RState} {c : RM β} {Q : β → Store → Prop}
    (h : Runs P env fe s₀ c (fun st r => Q r st)) : Step P env fe s₀ c Q :=
  step_iff_run.mpr h

theorem runs_of_step {β : Type} {s₀ : RState} {c : RM β} {Q : β → Store → Prop}
    (h : Step P env fe s₀ c Q) : Runs P env fe s₀ c (fun st r => Q r st) :=
  step_iff_run.mp h

/-- A step under an opened binder (`withOpen_runs`): what is known of the answer inside, and what that gives outside. -/
theorem step_openQ (henv : EnvWF env) {β : Type} {s₀ : RState} {d : Nat} {T : H} {DOM : Expr} {body : H → RM β} {Q Q' : β → Store → Prop} {first : Bool}
    (hs : KOKL P env fe s₀) (hT : s₀.store.decodeE T = some DOM) (hw : Expr.WScoped d DOM)
    (hb : ∀ v s₁, OpenOK P env fe s₀ s₁ d v DOM → Step P env fe s₁ (body v) Q')
    (hq : ∀ st r, Q' r st → (∀ g E, st.decodeE g = some E → Expr.WScoped d E → (st.withCtx s₀.store.ctx).decodeE g = some E) →
      Q r (st.withCtx s₀.store.ctx)) : Step P env fe s₀ (withOpen d T body first) Q :=
  step_of_runs (withOpen_runs (body := body) (Q := fun st x => Q x st) (Q' := fun st x => Q' x st) henv hs hT hw (fun v s₁ h => runs_of_step (hb v s₁ h))
    fun st r _ h hk => hq st r h hk)

/-- A step under an opened binder, for an answer that names no term. -/
theorem step_open (henv : EnvWF env) {β : Type} {s₀ : RState} {d : Nat} {T : H} {DOM : Expr} {body : H → RM β} {φ : β → Prop} {first : Bool} (hs : KOKL P env fe s₀)
    (hT : s₀.store.decodeE T = some DOM) (hw : Expr.WScoped d DOM)
    (hb : ∀ v s₁, OpenOK P env fe s₀ s₁ d v DOM → Step P env fe s₁ (body v) (fun x _ => φ x)) :
    Step P env fe s₀ (withOpen d T body first) (fun x _ => φ x) :=
  step_of_runs (withOpen_runs (body := body) (Q := fun _ x => φ x) (Q' := fun _ x => φ x) henv hs hT hw (fun v s₁ h => runs_of_step (hb v s₁ h)) fun _ _ _ h _ => h)

theorem kok_grow {s : RState} {st' : Store} (h : KOKL P env fe s) (hwf : st'.WF)
    (hg : Kept.Grows s.store st') : KOKL P env fe { s with store := st' } :=
  KOKL.grow h hwf hg

/-- The intern step keeps `KOKL`. -/
theorem kok_intern {s : RState} {v : Node} {h : Handle} {st' : Store} (hs : KOKL P env fe s)
    (hk : s.store.KidsOK v) (hi : s.store.intern v = some (h, st')) :
    KOKL P env fe { s with store := st' } :=
  kok_grow hs (intern_spec hs.wf hk hi).1 (Kept.intern_grows hs.wf hk hi)

theorem instLevelParamsH_spec {s₀ : RState} {ks : List H} {KS : List Name} {us e : H} {US : List Level}
    {E : Expr} (hs : KOKL P env fe s₀) (hks : ks.mapM s₀.store.decodeN = some KS)
    (hus : s₀.store.decodeLs us = some US) (he : s₀.store.decodeE e = some E) :
    Step P env fe s₀ (instLevelParamsH ks us e)
      (fun r st => st.decodeE r = some (E.instantiateLevelParams KS US)) :=
  step_iff_run.mpr (instLevelParamsH_runs hs hks hus he)

/-- `decodeList` (M3k) in M3a's list form `DecL`. -/
theorem decL_of_decodeList {st : Store} :
    ∀ {hs : List H} {es : List Expr}, st.decodeList hs = some es → DecL st hs es
  | [], es, h => by
    simp only [Store.decodeList, List.mapM_nil, pure, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | x :: xs, es, h => by
    simp only [Store.decodeList, List.mapM_cons, bind, Option.bind_eq_some_iff, pure,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, hv, vs, hvs, rfl⟩ := h
    have ih := decL_of_decodeList (st := st) (hs := xs) (es := vs) hvs
    simp only [DecL, List.map_cons, hv, List.cons.injEq, true_and] at ih ⊢
    exact ih

/-- M3a's `defEqListH` is con-leche's `defEqList`: from M3a's
`defEqListH_sim`. -/
theorem defEqListH_spec {eager : Bool} {k : KnotH} (hk : KnotSpec P env fe eager k) {s₀ : RState}
    {d : Nat} {as bs : List H} {As Bs : List Expr} (hs : KOKL P env fe s₀)
    (ha : s₀.store.decodeList as = some As) (hb : s₀.store.decodeList bs = some Bs)
    (hwa : ∀ x ∈ As, Expr.WScoped d x) (hwb : ∀ x ∈ Bs, Expr.WScoped d x) :
    Step P env fe s₀ (defEqListH fe eager k d as bs)
      (fun x _ => defEqList (R eager env) env d As Bs = .ok x) :=
  step_iff_run.mpr fun r s' hr =>
    defEqListH_sim hk as bs As Bs s₀ hs (decL_of_decodeList ha) (decL_of_decodeList hb) hwa hwb r s' hr

/-- M3a's `proofIrrelH` is con-leche's `proofIrrel`: from M3a's `proofIrrelH_sim`. -/
theorem proofIrrelH_spec {eager : Bool} {k : KnotH} (hk : KnotSpec P env fe eager k) {s₀ : RState}
    {d : Nat} {a b : H} {A B : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A)
    (hb : s₀.store.decodeE b = some B) (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) :
    Step P env fe s₀ (proofIrrelH fe eager k d a b)
      (fun x _ => proofIrrel (R eager env) d A B = .ok x) :=
  step_iff_run.mpr fun r s' hr => proofIrrelH_sim hk hs ha hb hwa hwb r s' hr

/-- M3a's `unitLikeLoopH` is con-leche's `unitLikeLoop` at con-leche's own budget: from M3a's `unitLikeLoopH_sim` (the
environment's well-formedness is taken from the context). -/
theorem unitLikeLoopH_spec {eager : Bool} {k : KnotH} (hk : KnotSpec P env fe eager k) {s₀ : RState}
    (n : Nat) {d : Nat} {t : H} {T : Expr} (hs : KOKL P env fe s₀) (ht : s₀.store.decodeE t = some T)
    (hw : Expr.WScoped d T) (henv : EnvWF env := by assumption) :
    Step P env fe s₀ (unitLikeLoopH fe eager k n d t)
      (fun x _ => unitLikeLoop (R eager env) env unitLikeFuel d T = .ok x) :=
  step_iff_run.mpr fun r s' hr => unitLikeLoopH_sim henv hk n d t T s₀ hs ht hw r s' hr

/-- con-leche's `iotaRec` answers `none` outside its recursor guard. -/
theorem iotaRec_ok_none {mode : CheckMode} {r : CoreFns} {env : Env} {d : Nat} {E : Expr}
    (h : ∀ c us, E.getAppFn = .const c us → ∀ cv mI rP isK rules,
      env.find? c = some (.recInfo cv mI rP isK rules) →
      ¬ (E.getAppArgs.length = mI + 1 ∧ us.length = cv.levelParams.length)) :
    iotaRec mode r env d E = .ok none := by
  unfold iotaRec
  split
  · rename_i c us hfn
    split
    · rename_i cv mI rP isK rules hfc
      have hg := h c us hfn cv mI rP isK rules hfc
      rw [ite_eq_right_iff.mpr (fun hh => absurd ⟨hh.1, hh.2.1⟩ hg)]
      rfl
    · rfl
  · rfl

end ConLecheX86.Link.M3c
