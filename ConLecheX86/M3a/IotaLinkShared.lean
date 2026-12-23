-- Follows con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE) in part.
module

public import ConLecheX86.M3a.IotaLinkBase
public import ConLecheX86.M3a.SharedLink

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

/-- The field loop of the unit-like test refines con-leche's `unitLikeFields`, given the field
test's refinement. -/
theorem unitLikeFieldsH_sim (hk : KnotSpec P env fe eager k) {ul : Nat → Handle → RM Bool}
    {ul' : Nat → Expr → CheckM Bool}
    (hul : ∀ (d : Nat) (e : Handle) (E : Expr) (s₀ : RState), KOKL P env fe s₀ →
      s₀.store.decodeE e = some E → Expr.WScoped d E →
      RunsA P env fe s₀ (ul d e) (fun _ x => ul' d E = .ok x)) :
    ∀ (n d : Nat) (t : Handle) (TE : Expr) (s₀ : RState), KOKL P env fe s₀ →
      s₀.store.decodeE t = some TE → Expr.WScoped d TE →
      RunsA P env fe s₀ (unitLikeFieldsH fe eager k ul n d t)
        (fun _ x => unitLikeFields (pureFns .verified eager env) ul' n d TE = .ok x) := by
  intro n
  induction n with
  | zero =>
    intro d t TE s₀ hs _ _
    simp only [unitLikeFieldsH]
    exact SharedL.runs_pure hs rfl
  | succ n ih =>
    intro d t TE s₀ hs ht hw
    simp only [unitLikeFieldsH]
    refine SharedL.runs_view_bind fun v hv => ?_
    by_cases hfv : ∃ a b, v = .forallE a b
    · obtain ⟨dom, body, rfl⟩ := hfv
      obtain ⟨DOM, BODY, rfl, hDOM, hBODY⟩ := SharedL.decodeE_forallE_of_view hs.wf hv ht
      have hwD := SharedL.wsc_dom hw
      have hwB := SharedL.wsc_open hw
      have hrest : ∀ s₁, KOKL P env fe s₁ → s₀.store.Ext s₁.store →
          RunsA P env fe s₁ (do
              let body' ← Red.inst1 body (← Red.mkE (.fvar d dom))
              unitLikeFieldsH fe eager k ul n (d + 1) body')
            (fun _ x => unitLikeFields (pureFns .verified eager env) ul' n (d + 1)
              (BODY.instantiate1 (.fvar d DOM)) = .ok x) := by
        intro s₁ hs₁ hx₁
        refine SharedL.runs_bind (SharedL.mkFVar_runs (i := d) hs₁ (decodeE_ext hx₁ hDOM))
          fun fv s₂ hs₂ hx₂ hfv => ?_
        refine SharedL.runs_bind (SharedL.inst1_runs hs₂ (decodeE_ext (hx₁.trans hx₂) hBODY) hfv)
          fun b' s₃ hs₃ _ hb' => ?_
        exact ih (d + 1) b' _ s₃ hs₃ hb' hwB
      refine SharedL.runs_bind (isPropTypeH_sim hk hs hDOM hwD) fun x s₁ hs₁ hx₁ hpx => ?_
      cases x with
      | true =>
        rw [if_pos rfl]
        refine SharedL.runs_mono (hrest s₁ hs₁ hx₁) fun st r _ h => ?_
        simp only [unitLikeFields, hpx, bind, Except.bind, ite_true]
        exact h
      | false =>
        rw [if_neg (by decide)]
        refine SharedL.runs_bind (hul d dom DOM s₁ hs₁ (decodeE_ext hx₁ hDOM) hwD)
          fun y s₂ hs₂ hx₂ hpy => ?_
        cases y with
        | true =>
          rw [if_pos rfl]
          refine SharedL.runs_mono (hrest s₂ hs₂ (hx₁.trans hx₂)) fun st r _ h => ?_
          simp only [unitLikeFields, hpx, hpy, bind, Except.bind, ite_true]
          exact h
        | false =>
          rw [if_neg (by decide)]
          refine SharedL.runs_pure hs₂ ?_
          simp only [unitLikeFields, hpx, hpy, bind, Except.bind] <;> rfl
    · have hnf : ∀ a b, v ≠ .forallE a b := fun a b h => hfv ⟨a, b, h⟩
      have hnE := SharedL.not_forallE_of_view hv hnf ht
      have hpure : unitLikeFields (pureFns .verified eager env) ul' (n + 1) d TE = .ok false := by
        cases TE <;> first | exact absurd rfl (hnE _ _) | rfl
      cases v <;> first | exact absurd rfl (hnf _ _) | exact SharedL.runs_pure hs hpure

/-- The structure arm of the unit-like test refines con-leche's `unitLikeStruct`, given the field
test's refinement (the telescope's scope: con-leche `unitLikeShape_WScoped`, which needs `EnvWF`). -/
theorem unitLikeStructH_sim (henv : EnvWF env) (hk : KnotSpec P env fe eager k)
    {ul : Nat → Handle → RM Bool} {ul' : Nat → Expr → CheckM Bool}
    (hul : ∀ (d : Nat) (e : Handle) (E : Expr) (s₀ : RState), KOKL P env fe s₀ →
      s₀.store.decodeE e = some E → Expr.WScoped d E →
      RunsA P env fe s₀ (ul d e) (fun _ x => ul' d E = .ok x))
    {d : Nat} {w : Handle} {W : Expr} {s₀ : RState} (hs : KOKL P env fe s₀)
    (hw : s₀.store.decodeE w = some W) (hwW : Expr.WScoped d W) :
    RunsA P env fe s₀ (unitLikeStructH fe eager k ul d w)
      (fun _ x => unitLikeStruct (pureFns .verified eager env) ul' env d W = .ok x) := by
  unfold unitLikeStructH
  refine SharedL.runs_bind (SharedL.unitLikeShapeH_runs hs hw) fun o s₁ hs₁ _ hrel => ?_
  unfold unitLikeStruct
  cases hsh : unitLikeShape env W with
  | none =>
    rw [hsh] at hrel
    cases o with
    | none => exact SharedL.runs_pure hs₁ rfl
    | some p => exact hrel.elim
  | some q =>
    obtain ⟨TELE, m⟩ := q
    rw [hsh] at hrel
    cases o with
    | none => exact hrel.elim
    | some p =>
      obtain ⟨tele, n⟩ := p
      obtain ⟨rfl, htele⟩ := hrel
      exact unitLikeFieldsH_sim hk hul n d tele TELE s₁ hs₁ htele
        (unitLikeShape_WScoped henv hwW hsh)

theorem unitLikeLoopH_sim (henv : EnvWF env) (hk : KnotSpec P env fe eager k) :
    ∀ (fuel d : Nat) (T : Handle) (TE : Expr) (s₀ : RState), KOKL P env fe s₀ →
      s₀.store.decodeE T = some TE → Expr.WScoped d TE →
      RunsA P env fe s₀ (unitLikeLoopH fe eager k fuel d T)
        (fun _ x => unitLikeLoop (pureFns .verified eager env) env fuel d TE = .ok x) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d T TE s₀ hs _ _
    simp only [unitLikeLoopH]
    exact SharedL.runs_pure hs rfl
  | succ fuel ih =>
    intro d T TE s₀ hs hT hw
    simp only [unitLikeLoopH]
    refine SharedL.runs_bind (SharedL.knot_whnf hk hs hT hw) ?_
    rintro w s₁ hs₁ hx₁ ⟨W, hW, hwW, hop⟩
    have hop' : (pureFns .verified eager env).whnf d TE = .ok W := hop
    refine SharedL.runs_view_bind fun v hv => ?_
    by_cases hfv : ∃ a b, v = .forallE a b
    · obtain ⟨dom, body, rfl⟩ := hfv
      obtain ⟨DOM, BODY, rfl, hDOM, hBODY⟩ := SharedL.decodeE_forallE_of_view hs₁.wf hv hW
      refine SharedL.runs_bind (SharedL.mkFVar_runs (i := d) hs₁ hDOM) fun fv s₂ hs₂ hx₂ hfv => ?_
      refine SharedL.runs_bind (SharedL.inst1_runs hs₂ (decodeE_ext hx₂ hBODY) hfv)
        fun b' s₃ hs₃ _ hb' => ?_
      refine SharedL.runs_mono (ih (d + 1) b' _ s₃ hs₃ hb' (SharedL.wsc_open hwW)) ?_
      intro st x _ h
      simp only [unitLikeLoop, hop', bind, Except.bind]
      exact h
    · have hnf : ∀ a b, v ≠ .forallE a b := fun a b h => hfv ⟨a, b, h⟩
      have hnE := SharedL.not_forallE_of_view hv hnf hW
      have hpure : ∀ x, unitLikeStruct (pureFns .verified eager env)
            (unitLikeLoop (pureFns .verified eager env) env fuel) env d W = .ok x →
          unitLikeLoop (pureFns .verified eager env) env (fuel + 1) d TE = .ok x := by
        intro x h
        simp only [unitLikeLoop, hop', bind, Except.bind]
        cases W <;> first | exact absurd rfl (hnE _ _) | exact h
      have hst := SharedL.runs_mono (unitLikeStructH_sim henv hk ih hs₁ hW hwW)
        fun st x _ h => hpure x h
      cases v <;> first | exact absurd rfl (hnf _ _) | exact hst

theorem formerSortLoopH_sim (hk : KnotSpec P env fe eager k) :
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
      refine SharedL.runs_bind (SharedL.mkFVar_runs (i := d) hs₁ hT) fun fv s₂ hs₂ hx₂ hfv => ?_
      refine SharedL.runs_bind (SharedL.inst1_runs hs₂ (decodeE_ext hx₂ hB) hfv) ?_
      intro b' s₃ hs₃ hx₃ hb'
      refine SharedL.runs_mono (ih (d + 1) b' _ s₃ hs₃ hb' (SharedL.wsc_open hwW)) ?_
      rintro st o - ⟨oL, hsim, hl⟩
      refine ⟨oL, hsim, ?_⟩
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
