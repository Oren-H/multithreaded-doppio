module

public import ConLecheX86.F2.Models.Head.LazyLink
public import ConLecheX86.F2.Models.Head.LazyBodyH

@[expose] public section

namespace ConLecheX86.Link.M3c

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.Head Std.WP
open scoped Lean.Order

/-- **What is asked of the loop**: its verdict is con-leche's, and where it leaves with a pair, con-leche's answer is what stands behind the loop on that pair. -/
def LoopOK (P env : Env) (fe : EnvV) (eager : Bool) (LR : Nat → H → H → RM LazyResH) : Prop :=
  ∀ {s₀ : RState} {d : Nat} {a b : H} {A B : Expr}, KOKL P env fe s₀ → s₀.store.decodeE a = some A → s₀.store.decodeE b = some B →
    Expr.WScoped d A → Expr.WScoped d B → Runs P env fe s₀ (LR d a b) (fun st r => match r with
      | .verdict v => rest .verified eager env d defeqLoopFuel A B = .ok v
      | .unknown a' b' => ∃ A' B', st.decodeE a' = some A' ∧ st.decodeE b' = some B' ∧ Expr.WScoped d A' ∧ Expr.WScoped d B' ∧
          rest .verified eager env d defeqLoopFuel A B = tail .verified eager env d A' B')

/-- **The statement of `defeqLazyH_spec`**, for any function in its place. -/
def LazyOK (P env : Env) (fe : EnvV) (eager : Bool) (DL : Nat → H → H → RM Bool) : Prop :=
  ∀ {s₀ : RState} {d : Nat} {a b : H} {A B : Expr}, KOKL P env fe s₀ → s₀.store.decodeE a = some A → s₀.store.decodeE b = some B →
    Expr.WScoped d A → Expr.WScoped d B → Step P env fe s₀ (DL d a b) (fun x _ => defeqLazy .verified eager (R eager env) env d A B = .ok x)

variable {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH} {s₀ : RState}

/-- **`lazyLoopH` is a loop with `LoopOK`.** -/
theorem lazyLoop_ok {UW : Nat → Option Nat → H → RM (Option (H × Nat))} {coded : H → Bool} (hk : KnotSpec P env fe eager k) (henv : EnvWF env)
    (hpt : ConLecheX86.Link.Head.TabCtor env) (hUW : UnfoldOK P env fe eager UW) (hcd : CodedOK P env fe coded) :
    LoopOK P env fe eager (fun d a b => lazyLoopH eager k fe UW coded d defeqLoopFuel a b) :=
  fun hs ha hb hwa hwb => (lazyLoopH_runs hk henv hpt hUW hcd defeqLoopFuel hs ha hb hwa hwb).mono fun st r _ h => by
    cases r with
    | verdict v => exact h _ (Nat.le_refl _)
    | unknown a' b' => obtain ⟨A', B', h1, h2, h3, h4, h⟩ := h; exact ⟨A', B', h1, h2, h3, h4, h _ (Nat.le_refl _)⟩

variable {PI : Nat → H → H → RM Bool} {LDS : Nat → H → H → RM DeltaStepH} {LR : Nat → H → H → RM LazyResH} {DL : Nat → H → H → RM Bool}

/-- **The lazy procedure is con-leche's.** -/
theorem defeqLazyLH_spec (hPI : PropIrrelOK P env fe eager PI) (hLDS : LazyStepOK P env fe eager LDS) (hLR : LoopOK P env fe eager LR) (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {d : Nat} {a b : H}
    {A B : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A)
    (hb : s₀.store.decodeE b = some B) (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) :
    Step P env fe s₀ (defeqLazyLH eager k fe PI LDS LR d a b)
      (fun x _ => defeqLazy .verified eager (R eager env) env d A B = .ok x) := by
  apply step_of_runs
  intro r s' hrun
  unfold defeqLazyLH at hrun
  show _ ∧ _ ∧ defeqLazy .verified eager (R eager env) env d A B = .ok r
  rw [Head.defeqLazy_eq]
  obtain ⟨q, s₁, k1, e1, q1, hrun1⟩ :=
    df_step_bind (runs_of_step (quickDefEqH_spec hk hs ha hb hwa hwb)) hrun
  clear hrun
  rw [q1, df_ok_bind]
  cases q with
  | some v =>
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun1
    exact ⟨k1, e1, rfl⟩
  | none =>
    dsimp only at hrun1 ⊢
    have ha1 := decodeE_ext e1 ha
    have hb1 := decodeE_ext e1 hb
    obtain ⟨p, s₂, k2, e2, q2, hrun2⟩ :=
      df_step_bind (runs_of_step (hPI k1 ha1 hb1 hwa hwb)) hrun1
    clear hrun1
    rw [q2, df_ok_bind]
    cases p with
    | true =>
      simp only [↓reduceIte] at hrun2 ⊢
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun2
      exact ⟨k2, e1.trans e2, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun2 ⊢
      have ha2 := decodeE_ext e2 ha1
      have hb2 := decodeE_ext e2 hb1
      obtain ⟨a', s₃, k3, e3, ⟨A', hA', hwA', qA'⟩, hrun3⟩ :=
        df_step_bind (df_whnfCore_runs hk true k2 ha2 hwa) hrun2
      clear hrun2
      have hb3 := decodeE_ext e3 hb2
      obtain ⟨b', s₄, k4, e4, ⟨B', hB', hwB', qB'⟩, hrun4⟩ :=
        df_step_bind (df_whnfCore_runs hk true k3 hb3 hwb) hrun3
      clear hrun3
      have hA'4 := decodeE_ext e4 hA'
      rw [show whnfCore .verified eager env d A true = .ok A' from qA', df_ok_bind,
        show whnfCore .verified eager env d B true = .ok B' from qB', df_ok_bind]
      have e14 : s₀.store.Ext s₄.store := e1.trans (e2.trans (e3.trans e4))
      unfold quickRest
      obtain ⟨q', s₅, k5, e5, q5, hrun5⟩ :=
        df_step_bind (runs_of_step (quickDefEqH_spec hk k4 hA'4 hB' hwA' hwB')) hrun4
      clear hrun4
      rw [q5, df_ok_bind]
      cases q' with
      | some v =>
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun5
        exact ⟨k5, e14.trans e5, rfl⟩
      | none =>
        dsimp only at hrun5 ⊢
        obtain ⟨lr, s₆, k6, e6, hlr, hrun6⟩ :=
          df_step_bind (hLR k5 (decodeE_ext e5 hA'4) (decodeE_ext e5 hB') hwA' hwB') hrun5
        clear hrun5
        have e16 : s₀.store.Ext s₆.store := e14.trans (e5.trans e6)
        cases lr with
        | verdict v =>
          obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun6
          exact ⟨k6, e16, hlr⟩
        | unknown a₁ b₁ =>
          obtain ⟨A₁, B₁, hA₁, hB₁, hwA₁, hwB₁, hlr⟩ := hlr
          dsimp only at hrun6 ⊢
          obtain ⟨k7, e7, q7⟩ := df_lazy_tailG hLDS hk henv k6 hA₁ hB₁ hwA₁ hwB₁ hrun6
          exact ⟨k7, e16.trans e7, hlr.trans q7⟩

/-- **The body meets the knot's statement of the comparison**, for every lazy procedure with `LazyOK`. -/
theorem defeqBodyLH_spec (hDL : LazyOK P env fe eager DL) (hk : KnotSpec P env fe eager k) :
    BodySpecV P env fe (defeqBodyLH eager k fe DL) (isDefEqCore .verified eager env) := by
  intro s₀ d a b A B hs ha hb hwa hwb
  refine triple_iff_run.mpr ?_
  intro r s' hrun
  show KOKL P env fe s' ∧ s₀.store.Ext s'.store ∧ isDefEqCore .verified eager env d A B = .ok r
  rw [isDefEqCore_unfold]
  unfold defeqBody
  unfold defeqBodyLH at hrun
  have hbeq : (a == b) = (A == B) := (beq_decodeE hs.wf ha hb).symm
  by_cases hab : (A == B) = true
  · rw [df_if_pos (hbeq ▸ hab)] at hrun
    rw [df_if_pos hab]
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun
    exact ⟨hs, Store.Ext.refl _, rfl⟩
  · rw [df_if_neg (fun h => hab (hbeq ▸ h))] at hrun
    rw [df_if_neg hab]
    obtain ⟨t, s₁, k1, e1, ⟨q1, qs1⟩, hrun1⟩ :=
      df_step_bind (runs_of_step (ctorTargetForH_spec (eager := eager) hs ha hb)) hrun
    clear hrun
    have ha1 := decodeE_ext e1 ha
    have hb1 := decodeE_ext e1 hb
    cases t with
    | some c =>
      obtain ⟨C, hC, hCt⟩ : ∃ C, s₁.store.decodeN c = some C ∧
          ctorTargetFor env eager A B = some C := by
        cases hct : ctorTargetFor env eager A B with
        | none => rw [hct] at qs1; simp at qs1
        | some C => exact ⟨C, by simpa [hct] using q1, rfl⟩
      rw [hCt]
      dsimp only at hrun1 ⊢
      obtain ⟨w, s₂, k2, e2, ⟨W, hW, hwW, qW⟩, hrun2⟩ :=
        df_step_bind (runs_of_step (step_of_runs (hk.whnf_runs k1 ha1 hwa))) hrun1
      clear hrun1
      rw [show (R eager env).whnf d A = .ok W from qW, df_ok_bind]
      obtain ⟨o, s₃, k3, e3, q3, hrun3⟩ :=
        df_step_bind (runs_of_step (ctorHeadAgainstH_spec k2 (decodeN_ext e2 hC) hW)) hrun2
      clear hrun2
      subst q3
      have e13 : s₀.store.Ext s₃.store := e1.trans (e2.trans e3)
      rcases hco : ctorHeadAgainst env C W with _ | ⟨_ | _⟩
      · rw [hco] at hrun3
        try rw [hco]
        dsimp only at hrun3 ⊢
        obtain ⟨k4, e4, q4⟩ := runs_of_step (hDL k3
          (decodeE_ext (e2.trans e3) ha1) (decodeE_ext (e2.trans e3) hb1) hwa hwb) r s' hrun3
        exact ⟨k4, e13.trans e4, q4⟩
      · rw [hco] at hrun3
        try rw [hco]
        dsimp only at hrun3 ⊢
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun3
        exact ⟨k3, e13, rfl⟩
      · rw [hco] at hrun3
        try rw [hco]
        dsimp only at hrun3 ⊢
        obtain ⟨k4, e4, q4⟩ := runs_of_step (hDL k3
          (decodeE_ext e3 hW) (decodeE_ext (e2.trans e3) hb1) hwW hwb) r s' hrun3
        exact ⟨k4, e13.trans e4, q4⟩
    | none =>
      have hCt : ctorTargetFor env eager A B = none := by simpa using q1.symm
      rw [hCt]
      dsimp only at hrun1 ⊢
      obtain ⟨t, s₂, k2, e2, ⟨q2, qs2⟩, hrun2⟩ :=
        df_step_bind (runs_of_step (ctorTargetForH_spec (eager := eager) k1 hb1 ha1)) hrun1
      clear hrun1
      have ha2 := decodeE_ext e2 ha1
      have hb2 := decodeE_ext e2 hb1
      have e12 : s₀.store.Ext s₂.store := e1.trans e2
      cases t with
      | some c =>
        obtain ⟨C, hC, hCt'⟩ : ∃ C, s₂.store.decodeN c = some C ∧
            ctorTargetFor env eager B A = some C := by
          cases hct : ctorTargetFor env eager B A with
          | none => rw [hct] at qs2; simp at qs2
          | some C => exact ⟨C, by simpa [hct] using q2, rfl⟩
        rw [hCt']
        dsimp only at hrun2 ⊢
        obtain ⟨w, s₃, k3, e3, ⟨W, hW, hwW, qW⟩, hrun3⟩ :=
          df_step_bind (runs_of_step (step_of_runs (hk.whnf_runs k2 hb2 hwb))) hrun2
        clear hrun2
        rw [show (R eager env).whnf d B = .ok W from qW, df_ok_bind]
        obtain ⟨o, s₄, k4, e4, q4, hrun4⟩ :=
          df_step_bind (runs_of_step (ctorHeadAgainstH_spec k3 (decodeN_ext e3 hC) hW)) hrun3
        clear hrun3
        subst q4
        have e14 : s₀.store.Ext s₄.store := e12.trans (e3.trans e4)
        rcases hco : ctorHeadAgainst env C W with _ | ⟨_ | _⟩
        · rw [hco] at hrun4
          try rw [hco]
          dsimp only at hrun4 ⊢
          obtain ⟨k5, e5, q5⟩ := runs_of_step (hDL k4
            (decodeE_ext (e3.trans e4) ha2) (decodeE_ext (e3.trans e4) hb2) hwa hwb) r s' hrun4
          exact ⟨k5, e14.trans e5, q5⟩
        · rw [hco] at hrun4
          try rw [hco]
          dsimp only at hrun4 ⊢
          obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun4
          exact ⟨k4, e14, rfl⟩
        · rw [hco] at hrun4
          try rw [hco]
          dsimp only at hrun4 ⊢
          obtain ⟨k5, e5, q5⟩ := runs_of_step (hDL k4
            (decodeE_ext (e3.trans e4) ha2) (decodeE_ext e4 hW) hwa hwW) r s' hrun4
          exact ⟨k5, e14.trans e5, q5⟩
      | none =>
        have hCt' : ctorTargetFor env eager B A = none := by simpa using q2.symm
        rw [hCt']
        dsimp only at hrun2 ⊢
        obtain ⟨k3, e3, q3⟩ := runs_of_step (hDL k2 ha2 hb2 hwa hwb) r s' hrun2
        exact ⟨k3, e12.trans e3, q3⟩

/-- **The body with `PI`, `LDS` and `LR`.** -/
theorem defeqBodyLB_spec {PIb : Bool → KnotH → Nat → H → H → RM Bool} {LDSb : Bool → KnotH → Nat → H → H → RM DeltaStepH}
    {LRb : Bool → KnotH → Nat → H → H → RM LazyResH} (hPIb : ∀ eager k, KnotSpec P env fe eager k → PropIrrelOK P env fe eager (PIb eager k))
    (hLDSb : ∀ eager k, KnotSpec P env fe eager k → EnvWF env → LazyStepOK P env fe eager (LDSb eager k))
    (hLRb : ∀ eager k, KnotSpec P env fe eager k → EnvWF env → LoopOK P env fe eager (LRb eager k)) (henv : EnvWF env) :
    ∀ eager k, KnotSpec P env fe eager k → BodySpecV P env fe (defeqBodyLB PIb LDSb LRb fe eager k) (isDefEqCore .verified eager env) :=
  fun eager k hk => defeqBodyLH_spec
    (fun hs ha hb hwa hwb => defeqLazyLH_spec (hPIb eager k hk) (hLDSb eager k hk henv) (hLRb eager k hk henv) hk henv hs ha hb hwa hwb) hk

end ConLecheX86.Link.M3c
