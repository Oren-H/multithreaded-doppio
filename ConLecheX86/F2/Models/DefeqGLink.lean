module

public import ConLecheX86.M3c.Link.Defeq
public import ConLecheX86.F2.Models.DefeqG

@[expose] public section

namespace ConLecheX86.Link.M3c

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link Std.WP
open scoped Lean.Order

/-- **The statement of `propIrrelH_spec`**, for any function in its place. -/
def PropIrrelOK (P env : Env) (fe : EnvV) (eager : Bool) (PI : Nat → H → H → RM Bool) : Prop :=
  ∀ {s₀ : RState} {d : Nat} {a b : H} {A B : Expr}, KOKL P env fe s₀ → s₀.store.decodeE a = some A →
    s₀.store.decodeE b = some B → Expr.WScoped d A → Expr.WScoped d B →
    Step P env fe s₀ (PI d a b) (fun x _ => propIrrel (R eager env) env d A B = .ok x)

/-- **The statement of `lazyDeltaStepH_spec`**, for any function in its place. -/
def LazyStepOK (P env : Env) (fe : EnvV) (eager : Bool) (LDS : Nat → H → H → RM DeltaStepH) : Prop :=
  ∀ {s₀ : RState} {d : Nat} {a b : H} {A B : Expr}, KOKL P env fe s₀ → s₀.store.decodeE a = some A →
    s₀.store.decodeE b = some B → Expr.WScoped d A → Expr.WScoped d B →
    Step P env fe s₀ (LDS d a b) (fun x st =>
      ∃ v, lazyDeltaStep .verified (R eager env) env d A B = .ok v ∧ DeltaSim d st x v)

theorem propIrrelH_ok {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH}
    (hk : KnotSpec P env fe eager k) : PropIrrelOK P env fe eager (propIrrelH k fe) :=
  fun hs ha hb hwa hwb => propIrrelH_spec hk hs ha hb hwa hwb

theorem lazyDeltaStepH_ok {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH}
    (hk : KnotSpec P env fe eager k) (henv : EnvWF env) : LazyStepOK P env fe eager (lazyDeltaStepH eager k fe) :=
  fun hs ha hb hwa hwb => lazyDeltaStepH_spec hk henv hs ha hb hwa hwb

variable {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH} {s₀ : RState}
variable {PI : Nat → H → H → RM Bool} {LDS : Nat → H → H → RM DeltaStepH}

theorem lazyDeltaReductionGH_spec (hLDS : LazyStepOK P env fe eager LDS) (hk : KnotSpec P env fe eager k) (henv : EnvWF env) (n : Nat)
    {d : Nat} {a b : H} {A B : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A)
    (hb : s₀.store.decodeE b = some B) (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) :
    Step P env fe s₀ (lazyDeltaReductionGH eager k fe LDS d n a b) (fun x st =>
      ∃ v, lazyDeltaReduction .verified eager (R eager env) env d n A B = .ok v ∧ LazySim d st x v) := by
  induction n generalizing s₀ a b A B with
  | zero =>
    rw [step_iff_run]
    intro x s' hr
    simp only [lazyDeltaReductionGH] at hr
    exact absurd hr RM.throw_ok
  | succ n ih =>
    rw [step_iff_run]
    intro x s' hr
    simp only [lazyDeltaReductionGH] at hr
    obtain ⟨o, s₁, hr₁, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨hs₁, hx₁, hoff⟩ := lazy_run (defeqOffsetH_spec hk hs ha hb hwa hwb) hr₁
    have ha₁ := decodeE_ext hx₁ ha
    have hb₁ := decodeE_ext hx₁ hb
    cases o with
    | some v =>
      simp only at hr
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
      exact ⟨hs₁, hx₁, .verdict v, by simp only [lazyDeltaReduction, hoff]; rfl, rfl⟩
    | none =>
      simp only at hr
      obtain ⟨fa, s₂, hr₂, hr⟩ := RM.bind_ok.mp hr
      obtain ⟨rfl, rfl⟩ := lazy_hasFvarH_ok.mp hr₂
      obtain ⟨fb, s₃, hr₃, hr⟩ := RM.bind_ok.mp hr
      obtain ⟨rfl, rfl⟩ := lazy_hasFvarH_ok.mp hr₃
      rw [hasFV_spec hs₁.wf ha₁, hasFV_spec hs₁.wf hb₁] at hr
      obtain ⟨oa, s₄, hr₄, hr⟩ := RM.bind_ok.mp hr
      obtain ⟨hs₄, hx₄, oa', hfa, hoa⟩ :=
        lazy_run (lazy_foldNat hk (eager || (!A.hasFvar && !B.hasFvar)) hs₁ ha₁ hwa) hr₄
      have ha₄ := decodeE_ext hx₄ ha₁
      have hb₄ := decodeE_ext hx₄ hb₁
      cases oa with
      | some a₂ =>
        obtain ⟨A₂, hA₂, rfl, hwA₂⟩ := hoa
        simp only at hr
        obtain ⟨c, s₅, hr₅, hr⟩ := RM.bind_ok.mp hr
        obtain ⟨hs₅, hx₅, hc⟩ := lazy_defeq_run hk hs₄ hA₂ hb₄ hwA₂ hwb hr₅
        have hpc : (R eager env).defeq d A₂ B = .ok c := hc
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
        exact ⟨hs₅, hx₁.trans (hx₄.trans hx₅), .verdict c, by
          simp only [lazyDeltaReduction, hoff, hfa]
          simp only [bind, Except.bind, hpc, pure, Except.pure], rfl⟩
      | none =>
        simp only [OptSim] at hoa
        subst hoa
        simp only at hr
        obtain ⟨ob, s₅, hr₅, hr⟩ := RM.bind_ok.mp hr
        obtain ⟨hs₅, hx₅, ob', hfb, hob⟩ :=
          lazy_run (lazy_foldNat hk (eager || (!A.hasFvar && !B.hasFvar)) hs₄ hb₄ hwb) hr₅
        have ha₅ := decodeE_ext hx₅ ha₄
        have hb₅ := decodeE_ext hx₅ hb₄
        have hx₀₅ := hx₁.trans (hx₄.trans hx₅)
        cases ob with
        | some b₂ =>
          obtain ⟨B₂, hB₂, rfl, hwB₂⟩ := hob
          simp only at hr
          obtain ⟨c, s₆, hr₆, hr⟩ := RM.bind_ok.mp hr
          obtain ⟨hs₆, hx₆, hc⟩ := lazy_defeq_run hk hs₅ ha₅ hB₂ hwa hwB₂ hr₆
          have hpc : (R eager env).defeq d A B₂ = .ok c := hc
          obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
          exact ⟨hs₆, hx₀₅.trans hx₆, .verdict c, by
            simp only [lazyDeltaReduction, hoff, hfa, hfb]
            simp only [bind, Except.bind, hpc, pure, Except.pure], rfl⟩
        | none =>
          simp only [OptSim] at hob
          subst hob
          simp only at hr
          obtain ⟨st, s₆, hr₆, hr⟩ := RM.bind_ok.mp hr
          obtain ⟨hs₆, hx₆, w, hw, hsim⟩ :=
            lazy_run (hLDS hs₅ ha₅ hb₅ hwa hwb) hr₆
          have hx₀₆ := hx₀₅.trans hx₆
          cases st with
          | cont a' b' =>
            obtain ⟨A', B', hA', hB', rfl, hwA', hwB'⟩ := hsim
            simp only at hr
            obtain ⟨hs', hx', u, hu, hsu⟩ := lazy_run (ih hs₆ hA' hB' hwA' hwB') hr
            exact ⟨hs', hx₀₆.trans hx', u, by
              simp only [lazyDeltaReduction, hoff, hfa, hfb]; rw [hw]; exact hu, hsu⟩
          | eq =>
            cases hsim
            simp only at hr
            obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
            exact ⟨hs₆, hx₀₆, .verdict true, by
              simp only [lazyDeltaReduction, hoff, hfa, hfb]; rw [hw]; rfl, rfl⟩
          | diff =>
            cases hsim
            simp only at hr
            obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
            exact ⟨hs₆, hx₀₆, .verdict false, by
              simp only [lazyDeltaReduction, hoff, hfa, hfb]; rw [hw]; rfl, rfl⟩
          | unknown =>
            cases hsim
            simp only at hr
            obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
            exact ⟨hs₆, hx₀₆, .unknown A B, by
              simp only [lazyDeltaReduction, hoff, hfa, hfb]; rw [hw]; rfl,
              A, B, decodeE_ext hx₆ ha₅, decodeE_ext hx₆ hb₅, rfl, hwa, hwb⟩

theorem lazyDeltaProjReductionGH_spec (hLDS : LazyStepOK P env fe eager LDS) (hk : KnotSpec P env fe eager k) (henv : EnvWF env) (n : Nat)
    {d : Nat} {sn : H} {SN : Name} {ip : Nat} {a b : H} {A B : Expr} (hs : KOKL P env fe s₀)
    (hsn : s₀.store.decodeN sn = some SN)
    (ha : s₀.store.decodeE a = some A) (hb : s₀.store.decodeE b = some B)
    (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) :
    Step P env fe s₀ (lazyDeltaProjReductionGH k fe LDS d sn ip n a b)
      (fun x _ => lazyDeltaProjReduction .verified (R eager env) env d SN ip n A B = .ok x) := by
  induction n generalizing s₀ a b A B with
  | zero =>
    rw [step_iff_run]
    intro x s' hr
    simp only [lazyDeltaProjReductionGH] at hr
    exact absurd hr RM.throw_ok
  | succ n ih =>
    rw [step_iff_run]
    intro x s' hr
    simp only [lazyDeltaProjReductionGH] at hr
    obtain ⟨st, s₁, hr₁, hr⟩ := RM.bind_ok.mp hr
    obtain ⟨hs₁, hx₁, w, hw, hsim⟩ := lazy_run (hLDS hs ha hb hwa hwb) hr₁
    have ha₁ := decodeE_ext hx₁ ha
    have hb₁ := decodeE_ext hx₁ hb
    have hsn₁ := decodeN_ext hx₁ hsn
    cases st with
    | cont a' b' =>
      obtain ⟨A', B', hA', hB', rfl, hwA', hwB'⟩ := hsim
      simp only at hr
      obtain ⟨hs', hx', hv⟩ := lazy_run (ih hs₁ hsn₁ hA' hB' hwA' hwB') hr
      exact ⟨hs', hx₁.trans hx', by simp only [lazyDeltaProjReduction]; rw [hw]; exact hv⟩
    | eq =>
      cases hsim
      simp only at hr
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
      exact ⟨hs₁, hx₁, by simp only [lazyDeltaProjReduction]; rw [hw]; rfl⟩
    | diff =>
      cases hsim
      simp only at hr
      obtain ⟨hs', hx', hv⟩ := lazy_run (lazy_projTail hk hs₁ hsn₁ ha₁ hb₁ hwa hwb) hr
      exact ⟨hs', hx₁.trans hx', by simp only [lazyDeltaProjReduction]; rw [hw]; exact hv⟩
    | unknown =>
      cases hsim
      simp only at hr
      obtain ⟨hs', hx', hv⟩ := lazy_run (lazy_projTail hk hs₁ hsn₁ ha₁ hb₁ hwa hwb) hr
      exact ⟨hs', hx₁.trans hx', by simp only [lazyDeltaProjReduction]; rw [hw]; exact hv⟩

theorem defeqProjPairGH_spec (hLDS : LazyStepOK P env fe eager LDS) (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {d : Nat} {a b : H}
    {A B : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A)
    (hb : s₀.store.decodeE b = some B) (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) :
    Step P env fe s₀ (defeqProjPairGH k fe LDS d a b)
      (fun x _ => defeqProjPair .verified (R eager env) env d A B = .ok x) := by
  rw [step_iff_run]
  intro x s' hr
  simp only [defeqProjPairGH] at hr
  obtain ⟨va, s₁, hr₁, hrA⟩ := RM.bind_ok.mp hr
  obtain ⟨hva, rfl⟩ := viewE_ok.mp hr₁
  obtain ⟨vb, s₂, hr₂, hrB⟩ := RM.bind_ok.mp hrA
  obtain ⟨hvb, rfl⟩ := viewE_ok.mp hr₂
  clear hr hrA
  revert hrB
  split
  ·
    rename_i sh₁ i₁ eh₁ sh₂ i₂ eh₂
    intro hr
    have hda := decodeE_of_view hs.wf hva
    have hdb := decodeE_of_view hs.wf hvb
    rw [ha, eq_comm, opt2_eq_some] at hda
    rw [hb, eq_comm, opt2_eq_some] at hdb
    obtain ⟨S₁, E₁, hS₁, hE₁, rfl⟩ := hda
    obtain ⟨S₂, E₂, hS₂, hE₂, rfl⟩ := hdb
    have hwE₁ : Expr.WScoped d E₁ := by simpa [Expr.WScoped] using hwa
    have hwE₂ : Expr.WScoped d E₂ := by simpa [Expr.WScoped] using hwb
    have hbeq := beq_decodeN hs.wf hS₁ hS₂
    by_cases hc : (sh₁ == sh₂ && i₁ == i₂) = true
    · simp only [hc, ite_true] at hr
      obtain ⟨hs', hx', hv⟩ :=
        lazy_run (lazyDeltaProjReductionGH_spec hLDS hk henv defeqLoopFuel hs hS₁ hE₁ hE₂ hwE₁ hwE₂) hr
      refine ⟨hs', hx', ?_⟩
      simp only [defeqProjPair, hbeq, hc, ite_true]
      exact hv
    · simp only [hc, Bool.false_eq_true, ite_false] at hr
      obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
      refine ⟨hs, Store.Ext.refl _, ?_⟩
      simp only [defeqProjPair, hbeq, hc, Bool.false_eq_true, ite_false]
      rfl
  ·
    rename_i hnot
    intro hr
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
    refine ⟨hs, Store.Ext.refl _, ?_⟩
    unfold defeqProjPair
    split
    · rename_i S₁ i₁ E₁ S₂ i₂ E₂
      obtain ⟨nh₁, eh₁, hv₁, -, -, -, -⟩ := decodeE_proj_inv ha
      obtain ⟨nh₂, eh₂, hv₂, -, -, -, -⟩ := decodeE_proj_inv hb
      rw [hva] at hv₁
      rw [hvb] at hv₂
      cases hv₁
      cases hv₂
      exact (hnot _ _ _ _ _ _ rfl rfl).elim
    · rfl

/-- The tail of the lazy procedure past the lazy-delta loop's stuck pair. -/
theorem df_lazy_tailG (hLDS : LazyStepOK P env fe eager LDS) (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {s s' : RState}
    {d : Nat} {a b : H} {A B : Expr} {r : Bool} (hs : KOKL P env fe s)
    (ha : s.store.decodeE a = some A) (hb : s.store.decodeE b = some B)
    (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B)
    (hrun : (do
      if ← defeqProjPairGH k fe LDS d a b then pure true else
      if !(← headIsProjH a) && !(← headIsProjH b) then
        defeqStuckH eager k fe d a b else do
      let a₂ ← k.whnfCore false d a
      let b₂ ← k.whnfCore false d b
      if a₂ == a && b₂ == b then defeqStuckH eager k fe d a b
      else k.defeq d a₂ b₂ : RM Bool) s = .ok (r, s')) :
    KOKL P env fe s' ∧ s.store.Ext s'.store ∧
      (do
        if ← defeqProjPair .verified (R eager env) env d A B then pure true else
        if !A.headIsProj && !B.headIsProj then defeqStuck .verified (R eager env) env d A B else
        let a₂ ← (R eager env).whnfCore false d A
        let b₂ ← (R eager env).whnfCore false d B
        if a₂ == A && b₂ == B then defeqStuck .verified (R eager env) env d A B
        else (R eager env).defeq d a₂ b₂ : CheckM Bool) = .ok r := by
  obtain ⟨p, s₁, k1, e1, q1, hrun1⟩ :=
    df_step_bind (runs_of_step (defeqProjPairGH_spec hLDS hk henv hs ha hb hwa hwb)) hrun
  clear hrun
  have ha1 := decodeE_ext e1 ha
  have hb1 := decodeE_ext e1 hb
  rw [q1, df_ok_bind]
  cases p with
  | true =>
    simp only [↓reduceIte] at hrun1 ⊢
    obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun1
    exact ⟨k1, e1, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun1 ⊢
    obtain ⟨pa, s₂, k2, e2, q2, hrun2⟩ :=
      df_step_bind (runs_of_step (headIsProjH_spec k1 ha1)) hrun1
    clear hrun1
    have ha2 := decodeE_ext e2 ha1
    have hb2 := decodeE_ext e2 hb1
    obtain ⟨pb, s₃, k3, e3, q3, hrun3⟩ :=
      df_step_bind (runs_of_step (headIsProjH_spec k2 hb2)) hrun2
    clear hrun2
    subst q2
    subst q3
    have e13 : s.store.Ext s₃.store := e1.trans (e2.trans e3)
    have ha3 := decodeE_ext e3 ha2
    have hb3 := decodeE_ext e3 hb2
    by_cases hnp : (!A.headIsProj && !B.headIsProj) = true
    · rw [df_if_pos hnp] at hrun3
      rw [df_if_pos hnp]
      obtain ⟨k4, e4, q4⟩ := runs_of_step (defeqStuckH_spec hk henv k3 ha3 hb3 hwa hwb) r s' hrun3
      exact ⟨k4, e13.trans e4, q4⟩
    · rw [df_if_neg hnp] at hrun3
      rw [df_if_neg hnp]
      obtain ⟨a₂, s₄, k4, e4, ⟨A₂, hA₂, hwA₂, qA₂⟩, hrun4⟩ :=
        df_step_bind (df_whnfCore_runs hk false k3 ha3 hwa) hrun3
      clear hrun3
      have ha4 := decodeE_ext e4 ha3
      have hb4 := decodeE_ext e4 hb3
      obtain ⟨b₂, s₅, k5, e5, ⟨B₂, hB₂, hwB₂, qB₂⟩, hrun5⟩ :=
        df_step_bind (df_whnfCore_runs hk false k4 hb4 hwb) hrun4
      clear hrun4
      have ha5 := decodeE_ext e5 ha4
      have hb5 := decodeE_ext e5 hb4
      have hA₂5 := decodeE_ext e5 hA₂
      rw [show (R eager env).whnfCore false d A = .ok A₂ from qA₂, df_ok_bind,
        show (R eager env).whnfCore false d B = .ok B₂ from qB₂, df_ok_bind]
      have hbeq : (a₂ == a && b₂ == b) = (A₂ == A && B₂ == B) := by
        rw [beq_decodeE k5.wf hA₂5 ha5, beq_decodeE k5.wf hB₂ hb5]
      have e15 : s.store.Ext s₅.store := e13.trans (e4.trans e5)
      by_cases hu : (A₂ == A && B₂ == B) = true
      · rw [df_if_pos (hbeq ▸ hu)] at hrun5
        rw [df_if_pos hu]
        obtain ⟨k6, e6, q6⟩ := runs_of_step (defeqStuckH_spec hk henv k5 ha5 hb5 hwa hwb) r s' hrun5
        exact ⟨k6, e15.trans e6, q6⟩
      · rw [df_if_neg (fun h => hu (hbeq ▸ h))] at hrun5
        rw [df_if_neg hu]
        obtain ⟨k6, e6, q6⟩ := hk.defeq_runs k5 hA₂5 hB₂ hwA₂ hwB₂ r s' hrun5
        exact ⟨k6, e15.trans e6, q6⟩

theorem defeqLazyGH_spec (hPI : PropIrrelOK P env fe eager PI) (hLDS : LazyStepOK P env fe eager LDS) (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {d : Nat} {a b : H}
    {A B : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A)
    (hb : s₀.store.decodeE b = some B) (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) :
    Step P env fe s₀ (defeqLazyGH eager k fe PI LDS d a b)
      (fun x _ => defeqLazy .verified eager (R eager env) env d A B = .ok x) := by
  apply step_of_runs
  intro r s' hrun
  unfold defeqLazyGH at hrun
  unfold defeqLazy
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
      rw [show (R eager env).whnfCore true d A = .ok A' from qA', df_ok_bind,
        show (R eager env).whnfCore true d B = .ok B' from qB', df_ok_bind]
      have e14 : s₀.store.Ext s₄.store := e1.trans (e2.trans (e3.trans e4))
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
        obtain ⟨lr, s₆, k6, e6, ⟨lv, qlv, hlv⟩, hrun6⟩ :=
          df_step_bind (runs_of_step (lazyDeltaReductionGH_spec hLDS hk henv defeqLoopFuel k5
            (decodeE_ext e5 hA'4) (decodeE_ext e5 hB') hwA' hwB')) hrun5
        clear hrun5
        rw [qlv, df_ok_bind]
        have e16 : s₀.store.Ext s₆.store := e14.trans (e5.trans e6)
        cases lr with
        | verdict v =>
          simp only [LazySim] at hlv
          subst hlv
          obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hrun6
          exact ⟨k6, e16, rfl⟩
        | unknown a₁ b₁ =>
          obtain ⟨A₁, B₁, hA₁, hB₁, rfl, hwA₁, hwB₁⟩ := hlv
          dsimp only at hrun6 ⊢
          obtain ⟨k7, e7, q7⟩ := df_lazy_tailG hLDS hk henv k6 hA₁ hB₁ hwA₁ hwB₁ hrun6
          exact ⟨k7, e16.trans e7, q7⟩

/-- **M3c's defeq body meets its L-RED triple**. -/
theorem defeqBodyBG_spec {PIb : Bool → KnotH → Nat → H → H → RM Bool}
    {LDSb : Bool → KnotH → Nat → H → H → RM DeltaStepH}
    (hPIb : ∀ eager k, KnotSpec P env fe eager k → PropIrrelOK P env fe eager (PIb eager k))
    (hLDSb : ∀ eager k, KnotSpec P env fe eager k → EnvWF env → LazyStepOK P env fe eager (LDSb eager k))
    (henv : EnvWF env) :
    ∀ eager k, KnotSpec P env fe eager k →
      BodySpecV P env fe (defeqBodyBG PIb LDSb fe eager k) (isDefEqCore .verified eager env) := by
  intro eager k hk s₀ d a b A B hs ha hb hwa hwb
  refine triple_iff_run.mpr ?_
  intro r s' hrun
  show KOKL P env fe s' ∧ s₀.store.Ext s'.store ∧ isDefEqCore .verified eager env d A B = .ok r
  rw [isDefEqCore_unfold]
  unfold defeqBody
  simp only [defeqBodyBG] at hrun
  unfold defeqBodyGH at hrun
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
        obtain ⟨k4, e4, q4⟩ := runs_of_step (defeqLazyGH_spec (hPIb eager k hk) (hLDSb eager k hk henv) hk henv k3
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
        obtain ⟨k4, e4, q4⟩ := runs_of_step (defeqLazyGH_spec (hPIb eager k hk) (hLDSb eager k hk henv) hk henv k3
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
          obtain ⟨k5, e5, q5⟩ := runs_of_step (defeqLazyGH_spec (hPIb eager k hk) (hLDSb eager k hk henv) hk henv k4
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
          obtain ⟨k5, e5, q5⟩ := runs_of_step (defeqLazyGH_spec (hPIb eager k hk) (hLDSb eager k hk henv) hk henv k4
            (decodeE_ext (e3.trans e4) ha2) (decodeE_ext e4 hW) hwa hwW) r s' hrun4
          exact ⟨k5, e14.trans e5, q5⟩
      | none =>
        have hCt' : ctorTargetFor env eager B A = none := by simpa using q2.symm
        rw [hCt']
        dsimp only at hrun2 ⊢
        obtain ⟨k3, e3, q3⟩ := runs_of_step (defeqLazyGH_spec (hPIb eager k hk) (hLDSb eager k hk henv) hk henv k2 ha2 hb2 hwa hwb) r s' hrun2
        exact ⟨k3, e12.trans e3, q3⟩

theorem defeqBodyB_spec_viaG (henv : EnvWF env) :
    ∀ eager k, KnotSpec P env fe eager k →
      BodySpecV P env fe (defeqBodyB fe eager k) (isDefEqCore .verified eager env) := by
  rw [← defeqBodyBG_record]
  exact defeqBodyBG_spec (fun _ _ hk => propIrrelH_ok hk) (fun _ _ hk henv => lazyDeltaStepH_ok hk henv) henv

end ConLecheX86.Link.M3c
