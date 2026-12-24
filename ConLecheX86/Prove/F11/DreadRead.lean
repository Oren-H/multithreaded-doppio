-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.M4b.ClassRead
import ConLecheX86.Prove.F11.WalkPure

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind

set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.Dread

open ConLecheX86.Prove.F11.WalkPureAux

/-! ## The pure readings -/

/-- The head of an application spine (`getAppFn`). -/
def appFnP (st : Store) (h : Handle) : Handle :=
  match st.viewE? h with
  | some (.app f _) => if hc : f < h then appFnP st f else h
  | _ => h
termination_by h

/-- The arguments of an application spine (`getAppArgs`), outermost last. -/
def appArgsP (st : Store) (h : Handle) : List Handle :=
  match st.viewE? h with
  | some (.app f a) => if hc : f < h then appArgsP st f ++ [a] else []
  | _ => []
termination_by h

/-- The last argument of an application (`(getAppArgs e).getLast?`): word 1's high half of an `app` node. -/
def lastArgP (st : Store) (h : Handle) : Option Handle :=
  match st.viewE? h with
  | some (.app _ a) => some a
  | _ => none

/-- The body of a `∀`-telescope (`piResult`). -/
def piResP (st : Store) (h : Handle) : Handle :=
  match st.viewE? h with
  | some (.forallE _ b) => if hc : b < h then piResP st b else h
  | _ => h
termination_by h

/-- The binder types of a `∀`-telescope (`(piBinders e).1`). -/
def piTysP (st : Store) (h : Handle) : List Handle :=
  match st.viewE? h with
  | some (.forallE t b) => if hc : b < h then t :: piTysP st b else []
  | _ => []
termination_by h

/-- The index of the `fvar` head of an application spine (`fvarHead`). -/
def fvarHeadP (st : Store) (h : Handle) : Option Nat :=
  match st.viewE? (appFnP st h) with
  | some (.fvar i _) => some i
  | _ => none

/-- The type of an `fvar` node, the node itself otherwise (`fvarTypeD`). -/
def fvarTyP (st : Store) (h : Handle) : Handle :=
  match st.viewE? h with
  | some (.fvar _ t) => t
  | _ => h

/-- The name of a `const` node. -/
def constNameP (st : Store) (h : Handle) : Option Handle :=
  match st.viewE? h with
  | some (.const n _) => some n
  | _ => none

/-- The kind of an expression node, as `tagOf` answers it. -/
def tagE : NodeE → ETag
  | .bvar _ => .bvar | .fvar _ _ => .fvar | .sort _ => .sort | .const _ _ => .const
  | .app _ _ => .app | .lam _ _ => .lam | .forallE _ _ => .forallE | .letE _ _ _ => .letE
  | .natLit _ | .strLit _ => .lit | .proj _ _ _ => .proj

/-- One inductive hypothesis of a minor premise (the body of `classReadMinor`'s `filterMapM`). -/
def ihP (st : Store) (nP : Nat) (mp : List Nat) (d : Nat) (x : Handle) : Option (Nat × Nat) :=
  match fvarHeadP st (piResP st (fvarTyP st x)) with
  | none => none
  | some p2 =>
    match Ind.classOfMotiveVar nP mp p2 with
    | none => none
    | some t =>
      match lastArgP st (piResP st (fvarTyP st x)) with
      | none => none
      | some a =>
        match fvarHeadP st a with
        | none => none
        | some f => if d ≤ f then some (f - d, t) else none

/-- **The field's variable of a binder's reading has a number of its own**: where `ihP` compares a number with the
depth, that number is below `2 ^ 29`. From there on it is a name of an open context, and `classReadMinor` gives up. -/
def IhLow (st : Store) (nP : Nat) (mp : List Nat) (x : Handle) : Prop :=
  ∀ p2 tc a f, fvarHeadP st (piResP st (fvarTyP st x)) = some p2 → Ind.classOfMotiveVar nP mp p2 = some tc →
    lastArgP st (piResP st (fvarTyP st x)) = some a → fvarHeadP st a = some f → f < 2 ^ 29

section IhLow

variable {st : Store} {nP : Nat} {mp : List Nat} {x : Handle}

/-- No variable at the head of the type's result: nothing is compared. -/
theorem IhLow.of_head (h : fvarHeadP st (piResP st (fvarTyP st x)) = none) : IhLow st nP mp x := by
  intro _ _ _ _ h1; rw [h] at h1; cases h1

/-- The head is no motive. -/
theorem IhLow.of_class {p2 : Nat} (h : fvarHeadP st (piResP st (fvarTyP st x)) = some p2)
    (hc : Ind.classOfMotiveVar nP mp p2 = none) : IhLow st nP mp x := by
  intro _ _ _ _ h1 h2
  rw [h] at h1; cases h1
  rw [hc] at h2; cases h2

/-- No last argument. -/
theorem IhLow.of_last (h : lastArgP st (piResP st (fvarTyP st x)) = none) : IhLow st nP mp x := by
  intro _ _ _ _ _ _ h3; rw [h] at h3; cases h3

/-- The last argument's head is known: its number, if it is a variable, is below `2 ^ 29`. -/
theorem IhLow.of_field {a : Handle} (hl : lastArgP st (piResP st (fvarTyP st x)) = some a)
    (hf : ∀ f, fvarHeadP st a = some f → f < 2 ^ 29) : IhLow st nP mp x := by
  intro _ _ _ f _ _ h3 h4
  rw [hl] at h3; cases h3
  exact hf f h4

end IhLow

/-- **The tail of `classReadMinor`** after the opener answered `some (fvs, concl)`, at the store it left. -/
def minorTailP (st : Store) (nP : Nat) (mp : List Nat) (d : Nat) (fvs : List Handle) (concl : Handle) :
    Option Ind.ClassSlot :=
  match fvarHeadP st concl with
  | none => none
  | some p =>
    match Ind.classOfMotiveVar nP mp p with
    | none => none
    | some c =>
      match lastArgP st concl with
      | none => none
      | some last =>
        match constNameP st (appFnP st last) with
        | none => none
        | some cn => some (.minor c cn (fvs.filterMap (ihP st nP mp d)))

/-! ## Facts of the pure readings on a well-formed store -/

/-- An expression node of the store. -/
abbrev LiveX (st : Store) (h : Handle) : Prop := (st.viewE? h).isSome = true

theorem appFnP_app {st : Store} {h f a : Handle} (hv : st.viewE? h = some (.app f a)) (hf : f < h) :
    appFnP st h = appFnP st f := by
  rw [appFnP.eq_1, hv]; exact dite_eq_left hf

theorem appFnP_not {st : Store} {h : Handle} (hn : ∀ f a, st.viewE? h ≠ some (.app f a)) :
    appFnP st h = h := by
  rw [appFnP.eq_1]
  split
  · rename_i f a hv; exact absurd hv (hn f a)
  · rfl

theorem piResP_pi {st : Store} {h t b : Handle} (hv : st.viewE? h = some (.forallE t b)) (hb : b < h) :
    piResP st h = piResP st b := by
  rw [piResP.eq_1, hv]; exact dite_eq_left hb

theorem piResP_not {st : Store} {h : Handle} (hn : ∀ t b, st.viewE? h ≠ some (.forallE t b)) :
    piResP st h = h := by
  rw [piResP.eq_1]
  split
  · rename_i t b hv; exact absurd hv (hn t b)
  · rfl

theorem piTysP_pi {st : Store} {h t b : Handle} (hv : st.viewE? h = some (.forallE t b)) (hb : b < h) :
    piTysP st h = t :: piTysP st b := by
  rw [piTysP.eq_1, hv]; exact dite_eq_left hb

theorem piTysP_not {st : Store} {h : Handle} (hn : ∀ t b, st.viewE? h ≠ some (.forallE t b)) :
    piTysP st h = [] := by
  rw [piTysP.eq_1]
  split
  · rename_i t b hv; exact absurd hv (hn t b)
  · rfl

/-- The head of a spine is an expression node at or below the spine. -/
theorem appFnP_live {st : Store} (hwf : st.WF) (h : Handle) (hl : LiveX st h) :
    LiveX st (appFnP st h) ∧ appFnP st h ≤ h := by
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hl
  cases w with
  | app f a =>
    obtain ⟨⟨hf, hf3⟩, -⟩ := kids hwf hv
    rw [appFnP_app hv (lt3 hf3)]
    have := appFnP_live hwf f hf
    exact ⟨this.1, Nat.le_trans this.2 (Nat.le_of_lt (lt3 hf3))⟩
  | _ => rw [appFnP_not (by intro f a h; cases h.symm.trans hv)]; exact ⟨hl, Nat.le_refl _⟩
termination_by h
decreasing_by exact lt3 hf3

/-- The body of a telescope is an expression node at or below it. -/
theorem piResP_live {st : Store} (hwf : st.WF) (h : Handle) (hl : LiveX st h) :
    LiveX st (piResP st h) ∧ piResP st h ≤ h := by
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hl
  cases w with
  | forallE t b =>
    obtain ⟨-, ⟨hb, hb3⟩⟩ := kids hwf hv
    rw [piResP_pi hv (lt3 hb3)]
    have := piResP_live hwf b hb
    exact ⟨this.1, Nat.le_trans this.2 (Nat.le_of_lt (lt3 hb3))⟩
  | _ => rw [piResP_not (by intro t b h; cases h.symm.trans hv)]; exact ⟨hl, Nat.le_refl _⟩
termination_by h
decreasing_by exact lt3 hb3

/-! ## The runs of M4b's readers -/

variable {σ : Type} [IndCtx σ]

theorem tagOf_run {s : σ} {h : Handle} {w : NodeE} (hv : (IndCtx.store s).viewE? h = some w) :
    (tagOf (σ := σ) h).run s = .ok (tagE w, s) := by
  simp only [tagOf, getStore, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_ok, ok_bind]
  rw [hv]; cases w <;> rfl

theorem viewApp_run {s : σ} {h f a : Handle} (hv : (IndCtx.store s).viewE? h = some (.app f a)) :
    (viewApp (σ := σ) h).run s = .ok (some (f, a), s) := by
  simp only [viewApp, getStore, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_ok, ok_bind]
  rw [hv]; rfl

theorem viewBind_run_pi {s : σ} {h t b : Handle} (hv : (IndCtx.store s).viewE? h = some (.forallE t b)) :
    (viewBind (σ := σ) h).run s = .ok (some (t, b), s) := by
  simp only [viewBind, getStore, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_ok, ok_bind]
  rw [hv]; rfl

theorem viewFVarIdx_run {s : σ} {h : Handle} {i : Nat} {t : Handle}
    (hv : (IndCtx.store s).viewE? h = some (.fvar i t)) :
    (viewFVarIdx (σ := σ) h).run s = .ok (some i, s) := by
  simp only [viewFVarIdx, getStore, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_ok, ok_bind]
  rw [hv]; rfl

theorem viewFVarTy_run {s : σ} {h : Handle} {i : Nat} {t : Handle}
    (hv : (IndCtx.store s).viewE? h = some (.fvar i t)) :
    (viewFVarTy (σ := σ) h).run s = .ok (some t, s) := by
  simp only [viewFVarTy, getStore, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_ok, ok_bind]
  rw [hv]; rfl

theorem viewConst_run {s : σ} {h n us : Handle} (hv : (IndCtx.store s).viewE? h = some (.const n us)) :
    (viewConst (σ := σ) h).run s = .ok (some (n, us), s) := by
  simp only [viewConst, getStore, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_ok, ok_bind]
  rw [hv]; rfl

theorem getAppFn_run {s : σ} (hwf : (IndCtx.store s).WF) : ∀ (fuel : Nat) (h : Handle),
    LiveX (IndCtx.store s) h → h < 3 * fuel →
    (getAppFn (σ := σ) fuel h).run s = .ok (appFnP (IndCtx.store s) h, s)
  | 0, h, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, h, hl, hlt => by
    obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hl
    have hk := kids hwf hv
    rw [getAppFn.eq_2, StateT.run_bind, tagOf_run hv, ok_bind]
    cases w with
    | app f a =>
      obtain ⟨⟨hf, hf3⟩, -⟩ := hk
      simp only [tagE, beq_self_eq_true, ↓reduceIte]
      rw [StateT.run_bind, viewApp_run hv, ok_bind, appFnP_app hv (lt3 hf3)]
      exact getAppFn_run hwf fuel f hf (fuel_lt hf3 hlt)
    | _ =>
      rw [appFnP_not (by intro f a h; cases h.symm.trans hv)]
      rfl

theorem appArgsP_app {st : Store} {h f a : Handle} (hv : st.viewE? h = some (.app f a)) (hf : f < h) :
    appArgsP st h = appArgsP st f ++ [a] := by
  rw [appArgsP.eq_1, hv]; exact dite_eq_left hf

theorem appArgsP_not {st : Store} {h : Handle} (hn : ∀ f a, st.viewE? h ≠ some (.app f a)) :
    appArgsP st h = [] := by
  rw [appArgsP.eq_1]
  split
  · rename_i f a hv; exact absurd hv (hn f a)
  · rfl

theorem getAppArgs_run {s : σ} (hwf : (IndCtx.store s).WF) : ∀ (fuel : Nat) (h : Handle),
    LiveX (IndCtx.store s) h → h < 3 * fuel →
    (getAppArgs (σ := σ) fuel h).run s = .ok (appArgsP (IndCtx.store s) h, s)
  | 0, h, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, h, hl, hlt => by
    obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hl
    have hk := kids hwf hv
    rw [getAppArgs.eq_2, StateT.run_bind, tagOf_run hv, ok_bind]
    cases w with
    | app f a =>
      obtain ⟨⟨hf, hf3⟩, -⟩ := hk
      simp only [tagE, beq_self_eq_true, ↓reduceIte]
      rw [StateT.run_bind, viewApp_run hv, ok_bind, appArgsP_app hv (lt3 hf3)]
      simp only [StateT.run_bind, getAppArgs_run hwf fuel f hf (fuel_lt hf3 hlt), ok_bind, StateT.run_pure,
        pure_ok]
    | _ =>
      rw [appArgsP_not (by intro f a h; cases h.symm.trans hv)]
      rfl

/-- The last argument of a spine is word 1's high half of its outermost `app` node. -/
theorem appArgsP_getLast {st : Store} (hwf : st.WF) {h : Handle} (hl : LiveX st h) :
    (appArgsP st h).getLast? = lastArgP st h := by
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hl
  cases w with
  | app f a =>
    obtain ⟨⟨hf, hf3⟩, -⟩ := kids hwf hv
    rw [appArgsP_app hv (lt3 hf3)]
    simp [lastArgP, hv]
  | _ =>
    rw [appArgsP_not (by intro f a h; cases h.symm.trans hv)]
    simp [lastArgP, hv]

theorem piResult_run {s : σ} (hwf : (IndCtx.store s).WF) : ∀ (fuel : Nat) (h : Handle),
    LiveX (IndCtx.store s) h → h < 3 * fuel →
    (piResult (σ := σ) fuel h).run s = .ok (piResP (IndCtx.store s) h, s)
  | 0, h, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, h, hl, hlt => by
    obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hl
    have hk := kids hwf hv
    rw [piResult.eq_2, StateT.run_bind, tagOf_run hv, ok_bind]
    cases w with
    | forallE t b =>
      obtain ⟨-, ⟨hb, hb3⟩⟩ := hk
      simp only [tagE, beq_self_eq_true, ↓reduceIte]
      rw [StateT.run_bind, viewBind_run_pi hv, ok_bind, piResP_pi hv (lt3 hb3)]
      exact piResult_run hwf fuel b hb (fuel_lt hb3 hlt)
    | _ =>
      rw [piResP_not (by intro t b h; cases h.symm.trans hv)]
      rfl

theorem piBinders_run {s : σ} (hwf : (IndCtx.store s).WF) : ∀ (fuel : Nat) (h : Handle),
    LiveX (IndCtx.store s) h → h < 3 * fuel →
    (piBinders (σ := σ) fuel h).run s = .ok ((piTysP (IndCtx.store s) h, piResP (IndCtx.store s) h), s)
  | 0, h, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, h, hl, hlt => by
    obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hl
    have hk := kids hwf hv
    rw [piBinders.eq_2, StateT.run_bind, tagOf_run hv, ok_bind]
    cases w with
    | forallE t b =>
      obtain ⟨-, ⟨hb, hb3⟩⟩ := hk
      simp only [tagE, beq_self_eq_true, ↓reduceIte]
      rw [StateT.run_bind, viewBind_run_pi hv, ok_bind, piResP_pi hv (lt3 hb3), piTysP_pi hv (lt3 hb3)]
      simp only [StateT.run_bind, piBinders_run hwf fuel b hb (fuel_lt hb3 hlt), ok_bind, StateT.run_pure,
        pure_ok]
    | _ =>
      rw [piResP_not (by intro t b h; cases h.symm.trans hv), piTysP_not (by intro t b h; cases h.symm.trans hv)]
      rfl

theorem fvarTypeD_run {s : σ} {h : Handle} {w : NodeE} (hv : (IndCtx.store s).viewE? h = some w) :
    (fvarTypeD (σ := σ) h).run s = .ok (fvarTyP (IndCtx.store s) h, s) := by
  rw [fvarTypeD, StateT.run_bind, tagOf_run hv, ok_bind]
  cases w with
  | fvar i t =>
    simp only [tagE, beq_self_eq_true, ↓reduceIte]
    rw [StateT.run_bind, viewFVarTy_run hv, ok_bind]
    simp [fvarTyP, hv]; rfl
  | _ => simp only [fvarTyP, hv]; rfl

theorem fvarHead_run {s : σ} (hwf : (IndCtx.store s).WF) {h : Handle} (hl : LiveX (IndCtx.store s) h)
    (h32 : h < 2 ^ 32) :
    (fvarHead (σ := σ) h).run s = .ok (fvarHeadP (IndCtx.store s) h, s) := by
  rw [fvarHead, StateT.run_bind, getAppFn_run hwf _ h hl (lt_fuel h32), ok_bind]
  obtain ⟨hla, -⟩ := appFnP_live hwf h hl
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hla
  rw [StateT.run_bind, tagOf_run hv, ok_bind]
  cases w with
  | fvar i t =>
    simp only [tagE, beq_self_eq_true, ↓reduceIte]
    rw [StateT.run_bind, viewFVarIdx_run hv, ok_bind]
    simp [fvarHeadP, hv]; rfl
  | _ => simp only [fvarHeadP, hv]; rfl

omit [IndCtx σ] in
theorem filterMapM_run {α β : Type} {f : α → AM σ (Option β)} {g : α → Option β} {s : σ} :
    ∀ (l : List α), (∀ x ∈ l, (f x).run s = .ok (g x, s)) → (l.filterMapM f).run s = .ok (l.filterMap g, s)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.filterMapM_cons, StateT.run_bind, h x (by simp), ok_bind]
    have ih := filterMapM_run l (fun y hy => h y (by simp [hy]))
    cases hg : g x with
    | none => simp only [List.filterMap_cons, hg]; exact ih
    | some b =>
      simp only [List.filterMap_cons, hg, StateT.run_bind, ih, ok_bind]
      rfl

end ConLecheX86.Prove.F11.Dread
