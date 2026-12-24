module

public import ConLecheX86.F2.Models.Head.StepU
public import ConLecheX86.F2.Models.Head.UnfoldLink
public import ConLecheX86.F2.Models.FusedLink

@[expose] public section

namespace ConLecheX86.Link.M3c

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.Head Std.WP
open scoped Lean.Order

variable {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH} {s₀ : RState} {UW : Nat → Option Nat → H → RM (Option (H × Nat))}

/-- What an unfolding without a limit answers: con-leche's unfolding and its cheap normal form. -/
def OnceSim (eager : Bool) (env : Env) (d : Nat) (E : Expr) (st : Store) : Option (H × Nat) → Prop
  | none => unfoldDefinition env E = none
  | some r => ∃ E₂ W, unfoldDefinition env E = some E₂ ∧ (R eager env).whnfCore true d E₂ = .ok W ∧ st.decodeE r.1 = some W ∧ Expr.WScoped d W

theorem unfoldOnce_spec (hUW : UnfoldOK P env fe eager UW) {d : Nat} {e : H} {E : Expr} (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E)
    (hw : Expr.WScoped d E) : Step P env fe s₀ (UW d none e) (fun o st => OnceSim eager env d E st o) :=
  step_of_runs ((hUW (lim := none) hs he hw).mono fun st o _ h => by
    cases o with
    | none => exact h
    | some r =>
      obtain ⟨w, j⟩ := r
      obtain ⟨j', E₂, W, -, hd, hch, hW, hwW⟩ := h
      exact ⟨E₂, W, hd, (chain_none hch).2, hW, hwW⟩)

theorem lazyDeltaStepUH_spec (hUW : UnfoldOK P env fe eager UW) (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {d : Nat} {a b : H}
    {A B : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A)
    (hb : s₀.store.decodeE b = some B) (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) :
    Step P env fe s₀ (lazyDeltaStepUH eager k fe UW d a b) (fun x st =>
      ∃ v, lazyDeltaStep .verified (R eager env) env d A B = .ok v ∧ DeltaSim d st x v) := by
  rw [step_iff_run]
  intro x s' hr
  simp only [lazyDeltaStepUH] at hr
  obtain ⟨u₁, s₁, hr₁, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨hs₁, hx₁, rfl⟩ := lazy_run (unfoldableHeadH_spec hs ha) hr₁
  obtain ⟨u₂, s₂, hr₂, hr⟩ := RM.bind_ok.mp hr
  obtain ⟨hs₂, hx₂, rfl⟩ := lazy_run (unfoldableHeadH_spec hs₁ (decodeE_ext hx₁ hb)) hr₂
  have ha₂ := decodeE_ext (hx₁.trans hx₂) ha
  have hb₂ := decodeE_ext (hx₁.trans hx₂) hb
  have hx₀₂ := hx₁.trans hx₂
  cases hUA : unfoldableHead env A <;> cases hUB : unfoldableHead env B <;>
    simp only [hUA, hUB] at hr
  ·
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
    exact ⟨hs₂, hx₀₂, .unknown, by simp [lazyDeltaStep, hUA, hUB, pure, Except.pure], rfl⟩
  ·
    obtain ⟨oe, se, hre, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨hse, hxe, hoe⟩ := Red.strOfListExpandH_runs henv hs₂ ha₂ hb₂ oe se hre
    have hae := decodeE_ext hxe ha₂
    have hbe := decodeE_ext hxe hb₂
    cases hE : strOfListExpand env A B with
    | some A₂ =>
      cases oe with
      | none => rw [hE] at hoe; exact hoe.elim
      | some a₂ =>
        rw [hE] at hoe
        simp only at hr
        obtain ⟨hs', hx', v, hv, hsim⟩ :=
          lazy_run (deltaQuickH_spec hk henv hse hoe hbe (strOfListExpand_WScoped hE) hwb) hr
        exact ⟨hs', hx₀₂.trans (hxe.trans hx'), v, by
          simp only [lazyDeltaStep, hUA, hUB, hE]; exact hv, hsim⟩
    | none =>
    cases oe with
    | some a₂ => rw [hE] at hoe; exact hoe.elim
    | none =>
    simp only at hr
    replace hs₂ := hse
    replace hx₀₂ := hx₀₂.trans hxe
    clear hre hoe
    replace ha₂ := hae
    replace hb₂ := hbe
    obtain ⟨o, s₃, hr₃, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨hs₃, hx₃, o', ho', hoo⟩ := lazy_run (tryUnfoldProjAppH_spec hk hs₂ ha₂ hwa) hr₃
    have ha₃ := decodeE_ext hx₃ ha₂
    have hb₃ := decodeE_ext hx₃ hb₂
    cases o with
    | some a₂ =>
      obtain ⟨A₂, hA₂, rfl, hwA₂⟩ := hoo
      simp only at hr
      obtain ⟨hs', hx', v, hv, hsim⟩ := lazy_run (deltaQuickH_spec hk henv hs₃ hA₂ hb₃ hwA₂ hwb) hr
      exact ⟨hs', hx₀₂.trans (hx₃.trans hx'), v, by
        simp only [lazyDeltaStep, hUA, hUB, hE, ho', bind, Except.bind]; exact hv, hsim⟩
    | none =>
      simp only [OptSim] at hoo
      subst hoo
      simp only at hr
      obtain ⟨o₂, s₄, hr₄, hr⟩ := RM.bind_ok.mp hr
      obtain ⟨hs₄, hx₄, hu⟩ := lazy_run (unfoldOnce_spec hUW hs₃ hb₃ hwb) hr₄
      cases o₂ with
      | none =>
        simp only [OnceSim] at hu
        simp only at hr
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
        exact ⟨hs₄, hx₀₂.trans (hx₃.trans hx₄), .unknown, by
          simp [lazyDeltaStep, hUA, hUB, hE, ho', hu, bind, Except.bind, pure, Except.pure], rfl⟩
      | some r =>
        obtain ⟨b₃, j⟩ := r
        obtain ⟨B₂, B₃, hu', hop, hB₃, hwB₃⟩ := hu
        simp only at hr
        obtain ⟨hs', hx', v, hv, hsim⟩ :=
          lazy_run (deltaQuickH_spec hk henv hs₄ (decodeE_ext hx₄ ha₃) hB₃ hwa hwB₃) hr
        exact ⟨hs', hx₀₂.trans (hx₃.trans (hx₄.trans hx')), v, by
          simp only [lazyDeltaStep, hUA, hUB, hE, ho', hu', hop, bind, Except.bind]; exact hv, hsim⟩
  ·
    obtain ⟨oe, se, hre, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨hse, hxe, hoe⟩ := Red.strOfListExpandH_runs henv hs₂ hb₂ ha₂ oe se hre
    have hae := decodeE_ext hxe ha₂
    have hbe := decodeE_ext hxe hb₂
    cases hE : strOfListExpand env B A with
    | some B₂ =>
      cases oe with
      | none => rw [hE] at hoe; exact hoe.elim
      | some b₂ =>
        rw [hE] at hoe
        simp only at hr
        obtain ⟨hs', hx', v, hv, hsim⟩ :=
          lazy_run (deltaQuickH_spec hk henv hse hae hoe hwa (strOfListExpand_WScoped hE)) hr
        exact ⟨hs', hx₀₂.trans (hxe.trans hx'), v, by
          simp only [lazyDeltaStep, hUA, hUB, hE]; exact hv, hsim⟩
    | none =>
    cases oe with
    | some b₂ => rw [hE] at hoe; exact hoe.elim
    | none =>
    simp only at hr
    replace hs₂ := hse
    replace hx₀₂ := hx₀₂.trans hxe
    clear hre hoe
    replace ha₂ := hae
    replace hb₂ := hbe
    obtain ⟨o, s₃, hr₃, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨hs₃, hx₃, o', ho', hoo⟩ := lazy_run (tryUnfoldProjAppH_spec hk hs₂ hb₂ hwb) hr₃
    have ha₃ := decodeE_ext hx₃ ha₂
    have hb₃ := decodeE_ext hx₃ hb₂
    cases o with
    | some b₂ =>
      obtain ⟨B₂, hB₂, rfl, hwB₂⟩ := hoo
      simp only at hr
      obtain ⟨hs', hx', v, hv, hsim⟩ := lazy_run (deltaQuickH_spec hk henv hs₃ ha₃ hB₂ hwa hwB₂) hr
      exact ⟨hs', hx₀₂.trans (hx₃.trans hx'), v, by
        simp only [lazyDeltaStep, hUA, hUB, hE, ho', bind, Except.bind]; exact hv, hsim⟩
    | none =>
      simp only [OptSim] at hoo
      subst hoo
      simp only at hr
      obtain ⟨o₂, s₄, hr₄, hr⟩ := RM.bind_ok.mp hr
      obtain ⟨hs₄, hx₄, hu⟩ := lazy_run (unfoldOnce_spec hUW hs₃ ha₃ hwa) hr₄
      cases o₂ with
      | none =>
        simp only [OnceSim] at hu
        simp only at hr
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
        exact ⟨hs₄, hx₀₂.trans (hx₃.trans hx₄), .unknown, by
          simp [lazyDeltaStep, hUA, hUB, hE, ho', hu, bind, Except.bind, pure, Except.pure], rfl⟩
      | some r =>
        obtain ⟨a₃, j⟩ := r
        obtain ⟨A₂, A₃, hu', hop, hA₃, hwA₃⟩ := hu
        simp only at hr
        obtain ⟨hs', hx', v, hv, hsim⟩ :=
          lazy_run (deltaQuickH_spec hk henv hs₄ hA₃ (decodeE_ext hx₄ hb₃) hwA₃ hwb) hr
        exact ⟨hs', hx₀₂.trans (hx₃.trans (hx₄.trans hx')), v, by
          simp only [lazyDeltaStep, hUA, hUB, hE, ho', hu', hop, bind, Except.bind]; exact hv, hsim⟩
  ·
    obtain ⟨g₁, s₃, hr₃, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨hs₃, hx₃, rfl⟩ := lazy_run (headHintH_spec hs₂ ha₂) hr₃
    obtain ⟨g₂, s₄, hr₄, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨hs₄, hx₄, rfl⟩ := lazy_run (headHintH_spec hs₃ (decodeE_ext hx₃ hb₂)) hr₄
    have hx₀₄ := hx₀₂.trans (hx₃.trans hx₄)
    have ha₄ := decodeE_ext hx₀₄ ha
    have hb₄ := decodeE_ext hx₀₄ hb
    by_cases hlt₁ : (headHint env B).lt (headHint env A) = true
    ·
      simp only [hlt₁, ite_true] at hr
      obtain ⟨o, s₅, hr₅, hr⟩ := RM.bind_ok.mp hr
      obtain ⟨hs₅, hx₅, hu⟩ := lazy_run (unfoldOnce_spec hUW hs₄ ha₄ hwa) hr₅
      cases o with
      | none =>
        simp only [OnceSim] at hu
        simp only at hr
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
        exact ⟨hs₅, hx₀₄.trans hx₅, .unknown, by
          simp [lazyDeltaStep, hUA, hUB, hlt₁, hu, pure, Except.pure], rfl⟩
      | some r =>
        obtain ⟨a₃, j⟩ := r
        obtain ⟨A₂, A₃, hu', hop, hA₃, hwA₃⟩ := hu
        simp only at hr
        obtain ⟨hs', hx', v, hv, hsim⟩ :=
          lazy_run (deltaQuickH_spec hk henv hs₅ hA₃ (decodeE_ext hx₅ hb₄) hwA₃ hwb) hr
        exact ⟨hs', hx₀₄.trans (hx₅.trans hx'), v, by
          simp only [lazyDeltaStep, hUA, hUB, hlt₁, hu', ite_true, hop, bind, Except.bind]; exact hv,
          hsim⟩
    simp only [hlt₁, Bool.false_eq_true, ite_false] at hr
    by_cases hlt₂ : (headHint env A).lt (headHint env B) = true
    ·
      simp only [hlt₂, ite_true] at hr
      obtain ⟨o, s₅, hr₅, hr⟩ := RM.bind_ok.mp hr
      obtain ⟨hs₅, hx₅, hu⟩ := lazy_run (unfoldOnce_spec hUW hs₄ hb₄ hwb) hr₅
      cases o with
      | none =>
        simp only [OnceSim] at hu
        simp only at hr
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
        exact ⟨hs₅, hx₀₄.trans hx₅, .unknown, by
          simp [lazyDeltaStep, hUA, hUB, hlt₁, hlt₂, hu, pure, Except.pure], rfl⟩
      | some r =>
        obtain ⟨b₃, j⟩ := r
        obtain ⟨B₂, B₃, hu', hop, hB₃, hwB₃⟩ := hu
        simp only at hr
        obtain ⟨hs', hx', v, hv, hsim⟩ :=
          lazy_run (deltaQuickH_spec hk henv hs₅ (decodeE_ext hx₅ ha₄) hB₃ hwa hwB₃) hr
        exact ⟨hs', hx₀₄.trans (hx₅.trans hx'), v, by
          simp only [lazyDeltaStep, hUA, hUB, hlt₁, hlt₂, hu', ite_true, Bool.false_eq_true,
            ite_false, hop, bind, Except.bind]; exact hv, hsim⟩
    simp only [hlt₂, Bool.false_eq_true, ite_false] at hr
    obtain ⟨sm, s₅, hr₅, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨hs₅, hx₅, rfl⟩ := lazy_run (sameConstHeadsH_spec hs₄ ha₄ hb₄) hr₅
    have ha₅ := decodeE_ext hx₅ ha₄
    have hb₅ := decodeE_ext hx₅ hb₄
    obtain ⟨c, s₆, hr₆, hr⟩ := RM.bind_ok.mp hr
    have hc : KOKL P env fe s₆ ∧ s₅.store.Ext s₆.store ∧
        (if ((headHint env A).sameRegular (headHint env B) && sameConstHeads A B) = true then
          defeqSpine (R eager env) env d A B else pure false) = .ok c := by
      by_cases hcond : ((headHint env A).sameRegular (headHint env B) && sameConstHeads A B) = true
      · simp only [hcond, ite_true] at hr₆ ⊢
        exact lazy_run (defeqSpineH_spec hk hs₅ ha₅ hb₅ hwa hwb) hr₆
      · simp only [hcond, Bool.false_eq_true, ite_false] at hr₆ ⊢
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr₆
        exact ⟨hs₅, Store.Ext.refl _, rfl⟩
    obtain ⟨hs₆, hx₆, hcv⟩ := hc
    have hx₀₆ := hx₀₄.trans (hx₅.trans hx₆)
    cases c with
    | true =>
      simp only [ite_true] at hr
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
      exact ⟨hs₆, hx₀₆, .eq, by
        simp only [lazyDeltaStep, hUA, hUB, hlt₁, hlt₂, Bool.false_eq_true, ite_false]
        rw [hcv]; rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hr
      have hpre : lazyDeltaStep .verified (R eager env) env d A B =
          (match unfoldDefinition env A, unfoldDefinition env B with
            | some a₂, some b₂ => do
              let a₃ ← (R eager env).whnfCore true d a₂
              let b₃ ← (R eager env).whnfCore true d b₂
              deltaQuick .verified (R eager env) d a₃ b₃
            | _, _ => pure DeltaStep.unknown) := by
        simp only [lazyDeltaStep, hUA, hUB, hlt₁, hlt₂, Bool.false_eq_true, ite_false]
        rw [hcv]; rfl
      obtain ⟨o₁, s₇, hr₇, hr⟩ := RM.bind_ok.mp hr
      obtain ⟨hs₇, hx₇, hu₁⟩ :=
        lazy_run (unfoldOnce_spec hUW hs₆ (decodeE_ext hx₆ ha₅) hwa) hr₇
      cases o₁ with
      | none =>
        simp only [OnceSim] at hu₁
        simp only at hr
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
        exact ⟨hs₇, hx₀₆.trans hx₇, .unknown, by rw [hpre, hu₁]; rfl, rfl⟩
      | some r =>
        obtain ⟨a₃, j⟩ := r
        obtain ⟨A₂, A₃, hu₁', hop₁, hA₃, hwA₃⟩ := hu₁
        simp only at hr
        obtain ⟨o₂, s₈, hr₈, hr⟩ := RM.bind_ok.mp hr
        obtain ⟨hs₈, hx₈, hu₂⟩ :=
          lazy_run (unfoldOnce_spec hUW hs₇ (decodeE_ext (hx₆.trans hx₇) hb₅) hwb) hr₈
        have hx₀₈ := hx₀₆.trans (hx₇.trans hx₈)
        cases o₂ with
        | none =>
          simp only [OnceSim] at hu₂
          simp only at hr
          obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
          exact ⟨hs₈, hx₀₈, .unknown, by rw [hpre, hu₁', hu₂]; rfl, rfl⟩
        | some r =>
          obtain ⟨b₃, j⟩ := r
          obtain ⟨B₂, B₃, hu₂', hop₂, hB₃, hwB₃⟩ := hu₂
          simp only at hr
          obtain ⟨hs', hx', v, hv, hsim⟩ :=
            lazy_run (deltaQuickH_spec hk henv hs₈ (decodeE_ext hx₈ hA₃) hB₃ hwA₃ hwB₃) hr
          exact ⟨hs', hx₀₈.trans hx', v, by
            rw [hpre, hu₁', hu₂']
            simp only [hop₁, hop₂, bind, Except.bind]
            exact hv, hsim⟩

/-- **`lazy_delta_step` is con-leche's step.** -/
theorem lazyDeltaStepUH_ok (hUW : UnfoldOK P env fe eager UW) (hk : KnotSpec P env fe eager k) (henv : EnvWF env) :
    LazyStepOK P env fe eager (lazyDeltaStepUH eager k fe UW) :=
  fun hs ha hb hwa hwb => lazyDeltaStepUH_spec hUW hk henv hs ha hb hwa hwb

end ConLecheX86.Link.M3c
