-- Follows con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE) in part.
module

public import ConLecheX86.M3a.IotaLinkBase
public import ConLecheX86.M3a.SharedLink
public import ConLecheX86.Hand.Link.UnitPair
import ConLecheX86.M3k.Fresh

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

variable {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH}

/-! ## The exported helpers -/

theorem defEqListH_sim (hk : KnotSpec P env fe eager k) {d : Nat} :
    ∀ (as bs : List Handle) (asE bsE : List Expr) (s₀ : RState), KOKL P env fe s₀ →
      DecL s₀.store as asE → DecL s₀.store bs bsE → AllWSc d asE → AllWSc d bsE →
      RunsA P env fe s₀ (defEqListH fe eager k d as bs)
        (fun _ x => defEqList (pureFns .verified eager env) env d asE bsE = .ok x) := by
  intro as
  induction as with
  | nil =>
    intro bs asE bsE s₀ hs ha hb _ _
    rw [SharedL.decL_nil_left ha]
    cases bs with
    | nil =>
      rw [SharedL.decL_nil_left hb]
      simp only [defEqListH, defEqList]
      exact SharedL.runs_pure hs rfl
    | cons b bs =>
      obtain ⟨B, Bs, rfl, -, -⟩ := SharedL.decL_cons_left hb
      simp only [defEqListH, defEqList]
      exact SharedL.runs_pure hs rfl
  | cons a as ih =>
    intro bs asE bsE s₀ hs ha hb hwa hwb
    obtain ⟨A, As, rfl, hA, hAs⟩ := SharedL.decL_cons_left ha
    cases bs with
    | nil =>
      rw [SharedL.decL_nil_left hb]
      simp only [defEqListH, defEqList]
      exact SharedL.runs_pure hs rfl
    | cons b bs =>
      obtain ⟨B, Bs, rfl, hB, hBs⟩ := SharedL.decL_cons_left hb
      simp only [defEqListH]
      refine SharedL.runs_bind (SharedL.knot_defeq hk hs hA hB (hwa A (by simp))
        (hwb B (by simp))) ?_
      intro x s₁ hs₁ hx₁ hop
      have hop' : (pureFns .verified eager env).defeq d A B = .ok x := hop
      cases x with
      | true =>
        simp only [ite_true]
        refine SharedL.runs_mono (ih bs As Bs s₁ hs₁ (SharedL.decL_ext hx₁ hAs)
          (SharedL.decL_ext hx₁ hBs) (fun e he => hwa e (by simp [he]))
          (fun e he => hwb e (by simp [he]))) ?_
        intro st r _ h
        simp only [defEqList, hop', bind, Except.bind, ite_true]
        exact h
      | false =>
        refine SharedL.runs_pure hs₁ ?_
        simp only [defEqList, hop', bind, Except.bind]
        rfl

theorem proofIrrelH_sim (hk : KnotSpec P env fe eager k) {d : Nat} {a b : Handle} {aE bE : Expr}
    {s₀ : RState} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some aE)
    (hb : s₀.store.decodeE b = some bE) (hwa : Expr.WScoped d aE) (hwb : Expr.WScoped d bE) :
    RunsA P env fe s₀ (proofIrrelH fe eager k d a b)
      (fun _ x => proofIrrel (pureFns .verified eager env) d aE bE = .ok x) := by
  unfold proofIrrelH
  refine SharedL.runs_bind (SharedL.knot_inferIO hk hs ha hwa) ?_
  rintro ta s₁ hs₁ hx₁ ⟨TA, hTA, hwTA, hop1⟩
  refine SharedL.runs_bind (SharedL.knot_inferIO hk hs₁ hTA hwTA) ?_
  rintro tta s₂ hs₂ hx₂ ⟨TTA, hTTA, hwTTA, hop2⟩
  refine SharedL.runs_bind (SharedL.knot_whnf hk hs₂ hTTA hwTTA) ?_
  rintro wtta s₃ hs₃ hx₃ ⟨WTTA, hWTTA, hwWTTA, hop3⟩
  have hop1' : (pureFns .verified eager env).inferIO d aE = .ok TA := hop1
  have hop2' : (pureFns .verified eager env).inferIO d TA = .ok TTA := hop2
  have hop3' : (pureFns .verified eager env).whnf d TTA = .ok WTTA := hop3
  have hb₃ := decodeE_ext (hx₁.trans (hx₂.trans hx₃)) hb
  refine SharedL.runs_view_bind fun v hv => ?_
  by_cases hsv : ∃ u, v = .sort u
  · obtain ⟨uT, rfl⟩ := hsv
    obtain ⟨UT, rfl, huT⟩ := SharedL.decodeE_sort_of_view hs₃.wf hv hWTTA
    refine SharedL.runs_bind (SharedL.zeroL_runs hs₃) fun z s₄ hs₄ hx₄ hz => ?_
    refine SharedL.runs_bind (SharedL.isEquivLH_runs hs₄ (decodeL_ext hx₄ huT) hz) ?_
    rintro r s₅ hs₅ hx₅ rfl
    refine SharedL.runs_bind (SharedL.fueled_runs hs₅) ?_
    intro okA s₆ hs₆ hx₆ hlfA
    replace hlfA := Option.some.inj hlfA
    have hb₆ := decodeE_ext (hx₄.trans (hx₅.trans hx₆)) hb₃
    refine SharedL.runs_bind (SharedL.knot_inferIO hk hs₆ hb₆ hwb) ?_
    rintro tb s₇ hs₇ hx₇ ⟨TB, hTB, hwTB, hop4⟩
    refine SharedL.runs_bind (SharedL.knot_inferIO hk hs₇ hTB hwTB) ?_
    rintro ttb s₈ hs₈ hx₈ ⟨TTB, hTTB, hwTTB, hop5⟩
    refine SharedL.runs_bind (SharedL.knot_whnf hk hs₈ hTTB hwTTB) ?_
    rintro wttb s₉ hs₉ hx₉ ⟨WTTB, hWTTB, hwWTTB, hop6⟩
    have hop4' : (pureFns .verified eager env).inferIO d bE = .ok TB := hop4
    have hop5' : (pureFns .verified eager env).inferIO d TB = .ok TTB := hop5
    have hop6' : (pureFns .verified eager env).whnf d TTB = .ok WTTB := hop6
    refine SharedL.runs_view_bind fun v' hv' => ?_
    by_cases hsv' : ∃ u, v' = .sort u
    · obtain ⟨vT, rfl⟩ := hsv'
      obtain ⟨VT, rfl, hvT⟩ := SharedL.decodeE_sort_of_view hs₉.wf hv' hWTTB
      refine SharedL.runs_bind (SharedL.zeroL_runs hs₉) fun z' s₁₀ hs₁₀ hx₁₀ hz' => ?_
      refine SharedL.runs_bind (SharedL.isEquivLH_runs hs₁₀ (decodeL_ext hx₁₀ hvT) hz') ?_
      rintro r' s₁₁ hs₁₁ hx₁₁ rfl
      refine SharedL.runs_bind (SharedL.fueled_runs hs₁₁) ?_
      intro okB s₁₂ hs₁₂ hx₁₂ hlfB
      replace hlfB := Option.some.inj hlfB
      refine SharedL.runs_pure hs₁₂ ?_
      simp only [proofIrrel, hop1', hop2', hop3', hop4', hop5', hop6', hlfA, hlfB, bind,
        Except.bind] <;> rfl
    · have hns : ∀ u, v' ≠ .sort u := fun u h => hsv' ⟨u, h⟩
      have hnE := SharedL.not_sort_of_view hv' hns hWTTB
      have hpure : proofIrrel (pureFns .verified eager env) d aE bE = .ok false := by
        simp only [proofIrrel, hop1', hop2', hop3', hop4', hop5', hop6', hlfA, bind,
          Except.bind] <;> rfl
      cases v' <;> first | exact absurd rfl (hns _) | exact SharedL.runs_pure hs₉ hpure
  · have hns : ∀ u, v ≠ .sort u := fun u h => hsv ⟨u, h⟩
    have hnE := SharedL.not_sort_of_view hv hns hWTTA
    have hpure : proofIrrel (pureFns .verified eager env) d aE bE = .ok false := by
      simp only [proofIrrel, hop1', hop2', hop3', bind, Except.bind] <;> rfl
    cases v <;> first | exact absurd rfl (hns _) | exact SharedL.runs_pure hs₃ hpure

theorem isPropTypeH_sim (hk : KnotSpec P env fe eager k) {d : Nat} {T : Handle} {TE : Expr}
    {s₀ : RState} (hs : KOKL P env fe s₀) (hT : s₀.store.decodeE T = some TE)
    (hw : Expr.WScoped d TE) :
    RunsA P env fe s₀ (isPropTypeH fe eager k d T)
      (fun _ x => isPropType (pureFns .verified eager env) d TE = .ok x) := by
  unfold isPropTypeH
  refine SharedL.runs_bind (SharedL.knot_inferIO hk hs hT hw) ?_
  rintro tt s₁ hs₁ hx₁ ⟨TT, hTT, hwTT, hop1⟩
  refine SharedL.runs_bind (SharedL.knot_whnf hk hs₁ hTT hwTT) ?_
  rintro w s₂ hs₂ hx₂ ⟨W, hW, hwW, hop2⟩
  have hop1' : (pureFns .verified eager env).inferIO d TE = .ok TT := hop1
  have hop2' : (pureFns .verified eager env).whnf d TT = .ok W := hop2
  refine SharedL.runs_view_bind fun v hv => ?_
  by_cases hsv : ∃ u, v = .sort u
  · obtain ⟨u, rfl⟩ := hsv
    obtain ⟨U, rfl, hu⟩ := SharedL.decodeE_sort_of_view hs₂.wf hv hW
    refine SharedL.runs_bind (SharedL.zeroL_runs hs₂) fun z s₃ hs₃ hx₃ hz => ?_
    refine SharedL.runs_bind (SharedL.isEquivLH_runs hs₃ (decodeL_ext hx₃ hu) hz) ?_
    rintro r s₄ hs₄ hx₄ rfl
    refine SharedL.runs_mono (SharedL.fueled_runs hs₄) ?_
    intro st x _ h
    simp only [isPropType, hop1', hop2', bind, Except.bind, Option.some.inj h]
    rfl
  · have hns : ∀ u, v ≠ .sort u := fun u h => hsv ⟨u, h⟩
    have hnE := SharedL.not_sort_of_view hv hns hW
    have hpure : isPropType (pureFns .verified eager env) d TE = .ok false := by
      simp only [isPropType, hop1', hop2', bind, Except.bind] <;> rfl
    cases v <;> first | exact absurd rfl (hns _) | exact SharedL.runs_pure hs₂ hpure

/-- **The answer of the unit-like test for `T`**: all of con-leche's answers at once, whatever the budget (`UnitAns`); what it leans on resolves if `T` does. -/
def UAns (P env : Env) (eager : Bool) (st : Store) (T : Expr) (x : Bool) : Prop :=
  UnitAns (fun E => ConLecheX86.Model.ResT P T → ConLecheX86.Model.ResT P E) env eager st T x

open ConLecheX86.Link.UnitBudget in
/-- The same of the field loop. -/
def UFAns (P env : Env) (eager : Bool) (st : Store) (n d : Nat) (T : Expr) (x : Bool) : Prop :=
  ∃ o : Option Nat, x = o.isSome ∧ FAns .verified eager env n d T o ∧
    ∀ m, o = some m → Dense .verified eager env (StandsU st (fun E => ConLecheX86.Model.ResT P T → ConLecheX86.Model.ResT P E)) m

open ConLecheX86.Link.UnitBudget in
theorem UFAns.ext {eager : Bool} {st st' : Store} (hx : st.Ext st') {n d : Nat} {T : Expr} {x : Bool} (h : UFAns P env eager st n d T x) :
    UFAns P env eager st' n d T x :=
  let ⟨o, h1, h2, h3⟩ := h
  ⟨o, h1, h2, fun m hm => (h3 m hm).mono fun _ _ hE => hE.ext hx⟩

open ConLecheX86.Link.UnitBudget in
/-- The answers of the field loop, given the field test's. -/
theorem unitLikeFieldsH_sim (henv : EnvWF env) (hk : KnotSpec P env fe eager k) {ul : Nat → Handle → RM Bool}
    (hul : ∀ (d : Nat) (e : Handle) (E : Expr) (s₀ : RState), KOKL P env fe s₀ →
      s₀.store.decodeE e = some E → Expr.WScoped d E →
      RunsA P env fe s₀ (ul d e) (fun st x => UAns P env eager st E x)) :
    ∀ (n d : Nat) (t : Handle) (TE : Expr) (s₀ : RState), KOKL P env fe s₀ →
      s₀.store.decodeE t = some TE → Expr.WScoped d TE →
      RunsA P env fe s₀ (unitLikeFieldsH fe eager k ul n d t) (fun st x => UFAns P env eager st n d TE x) := by
  intro n
  induction n with
  | zero =>
    intro d t TE s₀ hs _ _
    simp only [unitLikeFieldsH]
    exact SharedL.runs_pure hs ⟨some 0, rfl, fans_zero, fun m hm => by cases hm; exact Dense.zero⟩
  | succ n ih =>
    intro d t TE s₀ hs ht hw
    simp only [unitLikeFieldsH]
    refine SharedL.runs_view_bind fun v hv => ?_
    by_cases hfv : ∃ a b, v = .forallE a b
    · obtain ⟨dom, body, rfl⟩ := hfv
      obtain ⟨DOM, BODY, rfl, hDOM, hBODY⟩ := SharedL.decodeE_forallE_of_view hs.wf hv ht
      have hwD := SharedL.wsc_dom hw
      have hwB := SharedL.wsc_open hw
      have hRD : ConLecheX86.Model.ResT P (.forallE DOM BODY) → ConLecheX86.Model.ResT P DOM := fun h => (Kept.ExtT.res_forall.mp h).1
      have hRB : ConLecheX86.Model.ResT P (.forallE DOM BODY) → ConLecheX86.Model.ResT P (BODY.instantiate1 (.fvar d DOM)) := fun h =>
        Kept.ExtT.res_open (Kept.ExtT.res_forall.mp h).1 (Kept.ExtT.res_forall.mp h).2
      have hrest : ∀ s₁, KOKL P env fe s₁ → s₀.store.Ext s₁.store →
          RunsA P env fe s₁ (withOpen d dom fun fv => do
              let body' ← Red.inst1 body fv
              unitLikeFieldsH fe eager k ul n (d + 1) body')
            (fun st x => UFAns P env eager st n (d + 1) (BODY.instantiate1 (.fvar d DOM)) x) := by
        intro s₁ hs₁ hx₁
        exact SharedL.open_runsC henv hs₁ (decodeE_ext hx₁ hBODY) (decodeE_ext hx₁ hDOM) hw (fun _ _ _ h => h) fun b' s₃ hs₃ hb' => ih (d + 1) b' _ s₃ hs₃ hb' hwB
      refine SharedL.runs_bind (isPropTypeH_sim hk hs hDOM hwD) fun x s₁ hs₁ hx₁ hpx => ?_
      cases x with
      | true =>
        rw [if_pos rfl]
        refine SharedL.runs_mono (hrest s₁ hs₁ hx₁) fun st r _ h => ?_
        obtain ⟨o, h1, h2, h3⟩ := h
        exact ⟨o, h1, fans_prop hpx h2, fun m hm => (h3 m hm).mono fun _ _ hE => hE.mono fun hE h => hE (hRB h)⟩
      | false =>
        rw [if_neg (by decide)]
        refine SharedL.runs_bind (hul d dom DOM s₁ hs₁ (decodeE_ext hx₁ hDOM) hwD)
          fun y s₂ hs₂ hx₂ hpy => ?_
        obtain ⟨o₁, h1, h2, h3⟩ := hpy
        have h2d := h2 d hwD.to_wscopedB
        cases o₁ with
        | some m₁ =>
          subst h1
          refine SharedL.runs_mono (hrest s₂ hs₂ (hx₁.trans hx₂)) fun st r hx₃ h => ?_
          obtain ⟨o, g1, g2, g3⟩ := h
          refine ⟨maxO m₁ o, ?_, fans_yes hpx h2d g2, fun m hm => ?_⟩
          · rw [g1]; cases o <;> rfl
          · cases o with
            | none => cases hm
            | some m₂ =>
              cases hm
              exact ((h3 m₁ rfl).mono fun _ _ hE => (hE.ext hx₃).mono fun hE h => hE (hRD h)).max
                ((g3 m₂ rfl).mono fun _ _ hE => hE.mono fun hE h => hE (hRB h))
        | none =>
          subst h1
          exact SharedL.runs_pure hs₂ ⟨none, rfl, fans_no hpx h2d, fun m hm => nomatch hm⟩
    · have hnf : ∀ a b, v ≠ .forallE a b := fun a b h => hfv ⟨a, b, h⟩
      have hnE := SharedL.not_forallE_of_view hv hnf ht
      have hpure : UFAns P env eager s₀.store (n + 1) d TE false := ⟨none, rfl, fans_stop hnE, fun m hm => nomatch hm⟩
      cases v <;> first | exact absurd rfl (hnf _ _) | exact SharedL.runs_pure hs hpure

/-- A put under a pair keeps the invariant and grows the store. -/
theorem putBM_runs (henv : EnvWF env) {s₀ : RState} (hs : KOKL P env fe s₀) {i j : Handle} {a b : Expr} {r : Bool} (hi : s₀.store.decodeE i = some a)
    (hj : s₀.store.decodeE j = some b) {d : Nat} (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b)
    (hp : ∀ st, s₀.store.Ext st → PairPut P env eager st i j a b r) :
    RunsA P env fe s₀ (putBM fe eager i j r) (fun _ _ => True) := by
  intro u s' hr
  rw [putBM_run] at hr
  cases hf : s₀.freshFor fe i with
  | none => simp only [hf] at hr; cases hr
  | some s₂ =>
    simp only [hf] at hr
    obtain ⟨hs₂, -, -, hx₂, -⟩ := hs.freshFor hi hf
    split at hr
    · cases hg : s₂.freshFor fe j with
      | none => simp only [hg] at hr; cases hr
      | some s₃ =>
        simp only [hg, Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨-, rfl⟩ := hr
        obtain ⟨hs₃, -, -, hx₃, -⟩ := hs₂.freshFor (decodeE_ext hx₂ hj) hg
        have hx := hx₂.trans hx₃
        refine ⟨hs₃.putB henv (decodeE_ext hx hi) (decodeE_ext hx hj) hwa hwb (hp _ hx), ?_, trivial⟩
        rw [RState.store_putB]; exact hx
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hr
      obtain ⟨-, rfl⟩ := hr
      refine ⟨hs₂.putB henv (decodeE_ext hx₂ hi) (decodeE_ext hx₂ hj) hwa hwb (hp _ hx₂), ?_, trivial⟩
      rw [RState.store_putB]; exact hx₂

/-- **The kept answer at the door**: found, it is what the test says; not found, the test's own answer is kept. -/
theorem unitKeptH_sim (henv : EnvWF env) {go : Nat → Handle → RM Bool}
    (hgo : ∀ (d : Nat) (e : Handle) (E : Expr) (s₀ : RState), KOKL P env fe s₀ → s₀.store.decodeE e = some E → Expr.WScoped d E →
      RunsA P env fe s₀ (go d e) (fun st x => UAns P env eager st E x))
    (d : Nat) (T : Handle) (TE : Expr) (s₀ : RState) (hs : KOKL P env fe s₀) (hT : s₀.store.decodeE T = some TE) (hw : Expr.WScoped d TE) :
    RunsA P env fe s₀ (unitKeptH fe eager go d T) (fun st x => UAns P env eager st TE x) := by
  have hrun : unitKeptH fe eager go d T s₀ = (match (((s₀.memos eager).defeq).get? (T, T)).or (s₀.getF eager false (T, T)) with
      | some r => (pure r : RM Bool)
      | none => (do let r ← go d T; putBM fe eager T T r; pure r)) s₀ := rfl
  intro r s' hr
  rw [hrun] at hr
  cases hl : (((s₀.memos eager).defeq).get? (T, T)).or (s₀.getF eager false (T, T)) with
  | some r₀ =>
    rw [hl] at hr
    obtain ⟨ea, eb, ha, -, -, -, hop⟩ := (hs.memos eager).lasting (RState.lasting_look hl) s₀.store.ctx
    rw [show s₀.store.withCtx s₀.store.ctx = s₀.store from rfl, hT] at ha; cases ha
    exact SharedL.runs_pure (Q := fun st x => UAns P env eager st TE x) hs ((hop.2 rfl).mono fun _ hE _ => hE) r s' hr
  | none =>
    rw [hl] at hr
    refine (SharedL.runs_bind (hgo d T TE s₀ hs hT hw) fun x s₁ hs₁ hx₁ hu => ?_ : RunsA P env fe s₀ _ (fun st x => UAns P env eager st TE x)) r s' hr
    refine SharedL.runs_bind (putBM_runs henv hs₁ (decodeE_ext hx₁ hT) (decodeE_ext hx₁ hT) hw hw fun st hx => ⟨fun h => absurd rfl h, fun _ => hu.ext hx⟩)
      fun _ s₂ hs₂ hx₂ _ => ?_
    exact SharedL.runs_pure hs₂ (hu.ext hx₂)

open ConLecheX86.Link.UnitBudget in
/-- **The test's own answer.** -/
theorem unitLikeGoH_sim (henv : EnvWF env) (hk : KnotSpec P env fe eager k) :
    ∀ (fuel d : Nat) (T : Handle) (TE : Expr) (s₀ : RState), KOKL P env fe s₀ →
      s₀.store.decodeE T = some TE → Expr.WScoped d TE →
      RunsA P env fe s₀ (unitLikeGoH fe eager k fuel d T) (fun st x => UAns P env eager st TE x) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d T TE s₀ _ _ _
    simp only [unitLikeGoH]
    exact SharedL.runs_throw
  | succ fuel ih =>
    intro d T TE s₀ hs hT hw
    simp only [unitLikeGoH]
    refine SharedL.runs_bind (SharedL.knot_whnf hk hs hT hw) ?_
    rintro w s₁ hs₁ hx₁ ⟨W, hW, hwW, hop⟩
    have hop' : (pureFns .verified eager env).whnf d TE = .ok W := hop
    have hRW : ConLecheX86.Model.ResT P TE → ConLecheX86.Model.ResT P W := fun h => by
      have hr := (Kept.knot_extT .verified hs.ext eager).whnf d h
      exact hr.2 W (hr.1.symm.trans hop')
    have hstep : ∀ (st : Store) (o : Option Nat) (x : Bool), s₁.store.Ext st → x = o.isSome → AnsAt .verified eager env d TE (o.map (· + 1)) →
        (∀ m, o = some m → Dense .verified eager env (StandsU st (fun E => ConLecheX86.Model.ResT P TE → ConLecheX86.Model.ResT P E)) m) →
        UAns P env eager st TE x := fun st o x hx h1 h2 h3 => by
      refine ⟨o.map (· + 1), by rw [h1]; cases o <;> rfl, fun d' hd' => ansAt_depth henv hw (Expr.WScoped.of_wscopedB hd') h2, fun m hm => ?_⟩
      cases o with
      | none => cases hm
      | some m₀ =>
        cases hm
        exact (h3 m₀ rfl).succ (a := T) (.here (decodeE_ext (hx₁.trans hx) hT) fun h => h) hw h2
    refine SharedL.runs_view_bind fun v hv => ?_
    by_cases hfv : ∃ a b, v = .forallE a b
    · obtain ⟨dom, body, rfl⟩ := hfv
      obtain ⟨DOM, BODY, rfl, hDOM, hBODY⟩ := SharedL.decodeE_forallE_of_view hs₁.wf hv hW
      refine SharedL.runs_mono (SharedL.open_runsC henv hs₁ hBODY hDOM hwW (Q := fun st x => UAns P env eager st (BODY.instantiate1 (.fvar d DOM)) x)
        (fun _ _ _ h => h) fun b' s₃ hs₃ hb' => ih (d + 1) b' _ s₃ hs₃ hb' (SharedL.wsc_open hwW)) ?_
      intro st x hx₄ h
      obtain ⟨o, h1, h2, h3⟩ := h
      refine hstep st o x hx₄ h1 (ans_pi hop' (h2 (d + 1) (SharedL.wsc_open hwW).to_wscopedB)) fun m hm =>
        (h3 m hm).mono fun _ _ hE => hE.mono fun hE h => hE ?_
      have hf := Kept.ExtT.res_forall.mp (hRW h)
      exact Kept.ExtT.res_open hf.1 hf.2
    · have hnf : ∀ a b, v ≠ .forallE a b := fun a b h => hfv ⟨a, b, h⟩
      have hnE := SharedL.not_forallE_of_view hv hnf hW
      have hst : RunsA P env fe s₁ (unitLikeStructH fe eager k (unitKeptH fe eager (unitLikeGoH fe eager k fuel)) d w)
          (fun st x => UAns P env eager st TE x) := by
        unfold unitLikeStructH
        refine SharedL.runs_bind (SharedL.unitLikeShapeH_runs hs₁ hW) fun o s₂ hs₂ hx₂ hrel => ?_
        cases hsh : unitLikeShape env W with
        | none =>
          rw [hsh] at hrel
          cases o with
          | none => exact SharedL.runs_pure hs₂ (hstep _ none false hx₂ rfl (ans_struct hop' hnE (struct_none hsh)) fun m hm => nomatch hm)
          | some p => exact hrel.elim
        | some q =>
          obtain ⟨TELE, m⟩ := q
          rw [hsh] at hrel
          cases o with
          | none => exact hrel.elim
          | some p =>
            obtain ⟨tele, n⟩ := p
            obtain ⟨rfl, htele⟩ := hrel
            refine SharedL.runs_mono (unitLikeFieldsH_sim henv hk (unitKeptH_sim henv ih) n d tele TELE s₂ hs₂ htele
              (unitLikeShape_WScoped henv hwW hsh)) fun st x hx₃ h => ?_
            obtain ⟨o, h1, h2, h3⟩ := h
            refine hstep st o x (hx₂.trans hx₃) h1 (ans_struct hop' hnE (struct_some hsh h2)) fun m hm =>
              (h3 m hm).mono fun _ _ hE => hE.mono fun hE h => hE ?_
            have hRw := hRW h
            exact Kept.ExtT.res_unitLikeShape hs.ext hRw ((Kept.ExtT.unitLikeShape_ext hs.ext hRw).symm.trans hsh)
      cases v <;> first | exact absurd rfl (hnf _ _) | exact hst

/-- **`unitLikeLoopH` answers as con-leche's `unitLikeLoop` at con-leche's own budget** (`unitLikeFuel`), whatever its own. -/
theorem unitLikeLoopH_sim (henv : EnvWF env) (hk : KnotSpec P env fe eager k) (fuel d : Nat) (T : Handle) (TE : Expr) (s₀ : RState)
    (hs : KOKL P env fe s₀) (hT : s₀.store.decodeE T = some TE) (hw : Expr.WScoped d TE) :
    RunsA P env fe s₀ (unitLikeLoopH fe eager k fuel d T)
      (fun _ x => unitLikeLoop (pureFns .verified eager env) env unitLikeFuel d TE = .ok x) := by
  intro r s' hr
  obtain ⟨h1, h2, h3⟩ := unitKeptH_sim henv (unitLikeGoH_sim henv hk fuel) d T TE s₀ hs hT hw r s' hr
  exact ⟨h1, h2, h3.at_fuel henv h1.wf hw.to_wscopedB⟩

/-- A level's answer is the same whatever is open. -/
theorem simOL_withCtx {st : Store} {G : List Handle} {o : Option Handle} {oL : Option Level} (h : SimOL st o oL) : SimOL (st.withCtx G) o oL := by
  cases o <;> cases oL <;> first | exact h | (show (st.withCtx G).decodeL _ = _; rw [decodeL_withCtx]; exact h)

theorem formerSortLoopH_sim (henv : EnvWF env) (hk : KnotSpec P env fe eager k) :
    ∀ (n d : Nat) (e : Handle) (eE : Expr) (s₀ : RState), KOKL P env fe s₀ →
      s₀.store.decodeE e = some eE → Expr.WScoped d eE →
      RunsA P env fe s₀ (formerSortLoopH k d n e)
        (fun st o => ∃ oL, SimOL st o oL ∧
          formerSortLoop (pureFns .verified eager env).whnf d n eE = .ok oL) := by
  intro n
  induction n with
  | zero =>
    intro d e eE s₀ hs he hw
    simp only [formerSortLoopH]
    refine SharedL.runs_bind (SharedL.knot_whnf hk hs he hw) ?_
    rintro w s₁ hs₁ hx₁ ⟨W, hW, hwW, hop⟩
    have hop' : (pureFns .verified eager env).whnf d eE = .ok W := hop
    refine SharedL.runs_view_bind fun v hv => ?_
    by_cases hsv : ∃ u, v = .sort u
    · obtain ⟨u, rfl⟩ := hsv
      obtain ⟨U, rfl, hu⟩ := SharedL.decodeE_sort_of_view hs₁.wf hv hW
      refine SharedL.runs_pure hs₁ ⟨some U, hu, ?_⟩
      simp only [formerSortLoop, hop', bind, Except.bind]
      rfl
    · have hns : ∀ u, v ≠ .sort u := fun u h => hsv ⟨u, h⟩
      have hnE := SharedL.not_sort_of_view hv hns hW
      have hpure : formerSortLoop (pureFns .verified eager env).whnf d 0 eE = .ok none := by
        simp only [formerSortLoop, hop', bind, Except.bind] <;> rfl
      cases v <;> first | exact absurd rfl (hns _) | exact SharedL.runs_pure hs₁ ⟨none, trivial, hpure⟩
  | succ n ih =>
    intro d e eE s₀ hs he hw
    simp only [formerSortLoopH]
    refine SharedL.runs_bind (SharedL.knot_whnf hk hs he hw) ?_
    rintro w s₁ hs₁ hx₁ ⟨W, hW, hwW, hop⟩
    have hop' : (pureFns .verified eager env).whnf d eE = .ok W := hop
    refine SharedL.runs_view_bind fun v hv => ?_
    by_cases hfv : ∃ t b, v = .forallE t b
    · obtain ⟨t, b, rfl⟩ := hfv
      obtain ⟨T, B, rfl, hT, hB⟩ := SharedL.decodeE_forallE_of_view hs₁.wf hv hW
      have hwW' := hwW
      rw [Expr.WScoped] at hwW'
      refine SharedL.open_runs henv hs₁ hB hT hwW'.1 hwW'.2 (fun b' s₃ hs₃ _ hb' => ih (d + 1) b' _ s₃ hs₃ hb' (SharedL.wsc_open hwW)) ?_
      rintro st o - ⟨oL, hsim, hl⟩ -
      refine ⟨oL, simOL_withCtx hsim, ?_⟩
      simp only [formerSortLoop, hop', bind, Except.bind]
      exact hl
    · have hnf : ∀ t b, v ≠ .forallE t b := fun t b h => hfv ⟨t, b, h⟩
      have hnE := SharedL.not_forallE_of_view hv hnf hW
      have hpure : formerSortLoop (pureFns .verified eager env).whnf d (n + 1) eE = .ok none := by
        simp only [formerSortLoop, hop', bind, Except.bind] <;> rfl
      cases v <;> first | exact absurd rfl (hnf _ _) | exact SharedL.runs_pure hs₁ ⟨none, trivial, hpure⟩

theorem formerResSortH_sim {ty : Handle} {tyE : Expr} {s₀ : RState} (hs : KOKL P env fe s₀)
    (hty : s₀.store.decodeE ty = some tyE) :
    RunsA P env fe s₀ (formerResSortH ty) (fun st o => SimOL st o (formerResSort tyE)) := by
  unfold formerResSortH
  refine SharedL.runs_readS_bind fun r hr => ?_
  have hdr := SharedL.piResultS_decode hs.wf hty hr
  refine SharedL.runs_view_bind fun v hv => ?_
  by_cases hsv : ∃ u, v = .sort u
  · obtain ⟨u, rfl⟩ := hsv
    obtain ⟨U, hU, hu⟩ := SharedL.decodeE_sort_of_view hs.wf hv hdr
    refine SharedL.runs_pure hs ?_
    rw [formerResSort, hU]
    exact hu
  · have hns : ∀ u, v ≠ .sort u := fun u h => hsv ⟨u, h⟩
    have hnE := SharedL.not_sort_of_view hv hns hdr
    have hfr : formerResSort tyE = none := by
      unfold formerResSort
      split
      · rename_i s hs'; exact absurd hs' (hnE s)
      · rfl
    rw [hfr]
    cases v <;> first | exact absurd rfl (hns _) | exact SharedL.runs_pure hs trivial

end ConLecheX86.Link
