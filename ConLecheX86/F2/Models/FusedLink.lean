module

public import ConLecheX86.F2.Models.Fused
public import ConLecheX86.M3b.AsksRuns
public import ConLecheX86.M3c.Link.Lazy

@[expose] public section

namespace ConLecheX86.Link.M3c

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link Std.WP
open scoped Lean.Order

variable {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH} {s₀ : RState}

/-- What the fused unfold answers: `none` exactly where con-leche's `unfoldDefinition` answers `none`;
otherwise a handle of the cheap `whnfCore` of the unfolded term. -/
def FusedSim (eager : Bool) (env : Env) (d : Nat) (E : Expr) (st : Store) : Option H → Prop
  | none => unfoldDefinition env E = none
  | some r => ∃ E₂ V, unfoldDefinition env E = some E₂ ∧ (R eager env).whnfCore true d E₂ = .ok V ∧
      st.decodeE r = some V ∧ Expr.WScoped d V

/-! ## The pure side: the beta step on the unfolded term -/

/-- An application to a nonempty list is an application node. -/
theorem fused_mkAppN_cons : ∀ (f a : Expr) (rest : List Expr), ∃ F A, Expr.mkAppN f (a :: rest) = .app F A
  | f, a, [] => ⟨f, a, rfl⟩
  | f, a, b :: rest => fused_mkAppN_cons (.app f a) b rest

/-- The pure peel only continues (`betaPeelW` never answers `.done`). -/
theorem fused_betaPeelW_cont {d : Nat} :
    ∀ (xs : List Expr) (t : Expr) (acc : List Expr) {R : WhnfStep},
      betaPeelW .verified (pureFns .verified eager env) env d t acc xs = .ok R → ∃ e, R = .cont e
  | [], t, acc, R, h => by
    rw [betaPeelW_nil] at h
    cases h
    exact ⟨_, rfl⟩
  | a :: rest, t, acc, R, h => by
    by_cases hlam : ∃ ty body, t = Expr.lam ty body
    · obtain ⟨ty, body, rfl⟩ := hlam
      rw [betaPeelW_lam] at h
      exact fused_betaPeelW_cont rest body (a :: acc) h
    · rw [betaPeelW_ne_lam _ _ _ (fun ty b hh => hlam ⟨ty, b, hh⟩)] at h
      cases h
      exact ⟨_, rfl⟩

/-- **The beta step on `v a1 .. ak`, v a λ**: `whnfCore` of the unfolded application, cheap or not, answers
what it answers on the peel's continuation (con-leche `whnfCore_of_stepW_cont`). -/
theorem fused_whnfCore_lam {c : Bool} {d : Nat} {T B A0 E' W : Expr} {RS : List Expr}
    (hp : betaPeelW .verified (pureFns .verified eager env) env d B [A0] RS = .ok (.cont E'))
    (hW : whnfCore .verified eager env d E' c = .ok W) :
    whnfCore .verified eager env d (Expr.mkAppN (.lam T B) (A0 :: RS)) c = .ok W := by
  obtain ⟨F, A, hFA⟩ := fused_mkAppN_cons (.lam T B) A0 RS
  refine whnfCore_of_stepW_cont ?_ hW
  have hfn : (Expr.app F A).getAppFn = .lam T B := by
    rw [← hFA, Expr.getAppFn_mkAppN]; rfl
  have hargs : (Expr.app F A).getAppArgs = A0 :: RS := by
    rw [← hFA, Expr.getAppArgs_mkAppN]; rfl
  have hv : whnfCore .verified eager env d (Expr.app F A).getAppFn c = .ok (.lam T B) := by
    rw [hfn]; exact whnfCore_lam d T B
  rw [hFA, stepW_app hv, hargs, whnfAppW_lam]
  exact hp

/-! ## The handle side -/

/-- **The term the fused unfold reduces** (`fusedTermH`): it decodes to a term `E'`, well scoped, whose
`whnfCore` answer, cheap or not, is that of the unfolded application `mkAppN V As`. -/
theorem fusedTermH_runs {e : H} {d : Nat} {s₀ : RState} {v : H} {V : Expr} {args : List H} {As : List Expr}
    (hs : KOKL P env fe s₀) (hv : s₀.store.decodeE v = some V)
    (ha : s₀.store.decodeList args = some As) (hw : Expr.WScoped d (Expr.mkAppN V As)) :
    Runs P env fe s₀ (fusedTermH e v args) (fun st r => ∃ E', st.decodeE r = some E' ∧
      Expr.WScoped d E' ∧ ∀ c W, (R eager env).whnfCore c d E' = .ok W →
        (R eager env).whnfCore c d (Expr.mkAppN V As) = .ok W) := by
  unfold fusedTermH
  cases args with
  | nil =>
    simp only [Store.decodeList, List.mapM_nil, pure, Option.some.injEq] at ha; subst ha
    exact Runs.pure' hs ⟨V, hv, hw, fun _ W h => h⟩
  | cons a0 rest =>
    obtain ⟨X, hX⟩ := rd_view_some hv
    refine rd_bind_view hX ?_
    have hnl : Runs P env fe s₀ (Red.mkAppN v (a0 :: rest)) (fun st r => ∃ E', st.decodeE r = some E' ∧
        Expr.WScoped d E' ∧ ∀ c W, (R eager env).whnfCore c d E' = .ok W →
          (R eager env).whnfCore c d (Expr.mkAppN V As) = .ok W) :=
      (rd_mkAppN _ hs hv ha).mono fun _ _ _ hr => ⟨_, hr, hw, fun _ _ h => h⟩
    have sX := rd_shape hX hv
    cases X with
    | lam t b =>
      obtain ⟨T, B, -, hB, rfl⟩ := sX
      have ha' := ha
      unfold Store.decodeList at ha'
      obtain ⟨A0, RS, hA0, hRS, rfl⟩ := rd_mapM_cons ha'
      have hwV : Expr.WScoped d (Expr.lam T B) := by
        have := Expr.WScoped.getAppFn hw
        rwa [Expr.getAppFn_mkAppN] at this
      have hwB : Expr.WScoped d B := by
        have : Expr.WScoped d T ∧ Expr.WScoped d B := by simpa [Expr.WScoped] using hwV
        exact this.2
      have hwAs : ∀ x ∈ (A0 :: RS).toArray.toList, Expr.WScoped d x := by
        have := Expr.WScoped.getAppArgs hw
        rw [Expr.getAppArgs_mkAppN] at this
        simpa [Expr.getAppArgs] using this
      have hdec : ArgsDec s₀.store (a0 :: rest).toArray (A0 :: RS).toArray :=
        argsDec_of_decEs (by unfold Store.decEs; exact ha)
      have hbp := betaPeelH_runs (e := e) (eager := eager) (d := d) (args := (a0 :: rest).toArray)
        (As := (A0 :: RS).toArray) _ (s := 0) (i := 1) rfl (Nat.zero_le 1) (by simp) hs hB hwB hdec hwAs
      have e1 : ((A0 :: RS).toArray.extract 0 1).toList.reverse = [A0] := by simp
      have e2 : (A0 :: RS).toArray.toList.drop 1 = RS := by simp
      rw [e1, e2] at hbp
      have hbp' : Runs P env fe s₀ (betaPeelH e b 0 (a0 :: rest).toArray 1)
          (StepAns d (betaPeelW .verified (pureFns .verified eager env) env d B [A0] RS)) := hbp
      refine Runs.bind hbp' fun st s₁ _ hs₁ _ hst => ?_
      obtain ⟨R0, hR0, hrel⟩ := hst
      obtain ⟨E', rfl⟩ := fused_betaPeelW_cont _ _ _ hR0
      cases st with
      | done h => exact absurd hrel id
      | cont h =>
        obtain ⟨hE', hwE'⟩ := hrel
        exact Runs.pure' hs₁ ⟨E', hE', hwE', fun _ W hW => fused_whnfCore_lam hR0 hW⟩
    | _ => exact hnl

theorem unfoldWhnfCH_spec (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {d : Nat} {e : H}
    {E : Expr} (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E) (hw : Expr.WScoped d E) :
    Step P env fe s₀ (unfoldWhnfCH k fe d e) (fun o st => FusedSim eager env d E st o) := by
  apply step_of_runs; unfold unfoldWhnfCH
  refine rd_bind_appFn he fun hd hhd => ?_
  obtain ⟨X, hX⟩ := rd_view_some hhd
  refine rd_bind_view hX ?_
  generalize hGv : E.getAppFn = G at hhd
  have sG := rd_shape hX hhd
  cases X with
  | const n us =>
    obtain ⟨N, US, hN, hUS, rfl⟩ := sG
    refine rd_bind_findC hs hN fun o ho => ?_
    cases o with
    | none =>
      simp only at ho
      exact Runs.pure' hs (by simp only [FusedSim]; unfold unfoldDefinition; rw [hGv]; simp [ho])
    | some c =>
      obtain ⟨ci, hci, hfind⟩ := ho
      have hdc := rd_decCI hci
      cases c with
      | defnInfo v x hint =>
        obtain ⟨cv, val, hcv, hx, rfl⟩ := hdc
        refine Runs.bind_read (fun _ _ h => (lsLen_ok.mp h).2) fun m hm => ?_
        obtain ⟨rfl, -⟩ := rd_lsLen_eq hUS hm
        have hl := rd_mapM_length (rd_decCV hcv).2.1
        by_cases hlen : US.length = v.lps.length
        · simp only [hlen, ↓reduceIte]
          unfold constValH
          have hcvr : Runs P env fe s₀ (constValAtFH fe (constValMissH fe) hd) (fun st r => ∃ cv val hint,
              env.find? N = some (.defnInfo cv val hint) ∧
                st.decodeE r = some (val.instantiateLevelParams cv.levelParams US)) :=
            triple_iff_run.mp (constValAtFH_step rd_constValMiss s₀ hd N US hs hhd fun _ _ _ hf' => by
              rw [hfind] at hf'; cases hf'; exact hlen.trans hl.symm)
          refine Runs.bind hcvr fun w s₁ _ hs₁ x₁ hw₁ => ?_
          obtain ⟨cv', val', hint', hf', hw'⟩ := hw₁
          rw [hfind] at hf'; cases hf'
          refine Runs.bind_read (fun _ _ h => (rd_readS_ok.mp h).2) fun args hargs => ?_
          obtain ⟨l, hl', hdl⟩ := rd_appArgsAccS (decodeE_ext x₁ he) (acc := []) (As := []) rfl
          have := (rd_readS_ok.mp hargs).1; rw [hl'] at this; cases this
          have hu' : unfoldDefinition env E = some (Expr.mkAppN (val.instantiateLevelParams
              cv.levelParams US) (E.getAppArgs ++ [])) := by
            unfold unfoldDefinition; rw [hGv]; simp [hfind, hlen, hl]
          have hwE₂ := unfoldDefinition_WScoped henv hu' hw
          refine Runs.bind (fusedTermH_runs (eager := eager) hs₁ hw' hdl hwE₂)
            fun a s₂ _ hs₂ _ ha₂ => ?_
          obtain ⟨E', hE', hwE', himp⟩ := ha₂
          refine Runs.bind (triple_iff_run.mp (hk.whnfCore true s₂ d a E' hs₂ hE' hwE'))
            fun r s₃ _ hs₃ _ hr₃ => ?_
          obtain ⟨W, hW, hwW, hop⟩ := hr₃
          exact Runs.pure' hs₃ ⟨_, W, hu', himp true W hop, hW, hwW⟩
        · simp only [hlen, ↓reduceIte]
          exact Runs.pure' hs (by
            simp only [FusedSim]; unfold unfoldDefinition; rw [hGv]; simp [hfind, hl, hlen])
      | _ =>
        simp only at hdc; rd_dest hdc
        exact Runs.pure' hs (by simp only [FusedSim]; unfold unfoldDefinition; rw [hGv]; simp [hfind])
  | _ =>
    simp only at sG; rd_dest sG
    exact Runs.pure' hs (by simp only [FusedSim]; unfold unfoldDefinition; rw [hGv])

theorem askConstValH_run (fe : EnvV) (h : H) (σ : RState) : askConstValH fe h σ = constValH fe h (if (σ.constVal.get? h).isSome then σ else σ.asked) := by
  unfold askConstValH
  show (match σ.constVal.get? h with | some v => pure v | none => asks (constValH fe h) : RM H) σ = _
  cases hk : σ.constVal.get? h with
  | none => rfl
  | some v =>
    show _ = constValAtFH fe _ h σ
    unfold constValAtFH
    show _ = (match σ.constVal.get? h with | some i => pure i | none => _ : RM H) σ
    rw [hk]

theorem askConstValH_runs {s₀ : RState} {h : H} {Q : Store → H → Prop}
    (hr : ∀ τ : RState, (KOKL P env fe s₀ → KOKL P env fe τ) → τ.store = s₀.store → Runs P env fe τ (constValH fe h) Q) : Runs P env fe s₀ (askConstValH fe h) Q := by
  intro r s' h1
  rw [askConstValH_run] at h1
  split at h1
  · exact hr s₀ id rfl r s' h1
  · exact hr s₀.asked (fun h => h.asked) rfl r s' h1

/-- What the fused unfolding answers: `none` exactly where con-leche's `unfoldDefinition` answers `none`; otherwise a
handle of a term whose `whnfCore`, cheap or not, is that of the unfolded term. -/
def FusedTerm (eager : Bool) (env : Env) (d : Nat) (E : Expr) (st : Store) : Option H → Prop
  | none => unfoldDefinition env E = none
  | some a => ∃ E₂ E', unfoldDefinition env E = some E₂ ∧ st.decodeE a = some E' ∧ Expr.WScoped d E' ∧
      ∀ c W, (R eager env).whnfCore c d E' = .ok W → (R eager env).whnfCore c d E₂ = .ok W

/-- **The fused unfolding** (`whnf_core_ua`'s first half): the proof of `unfoldWhnfCH_spec` up to the term. -/
theorem unfoldFusedH_spec (eager : Bool) (henv : EnvWF env) {d : Nat} {e : H}
    {E : Expr} (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E) (hw : Expr.WScoped d E) :
    Step P env fe s₀ (unfoldFusedH fe e) (fun o st => FusedTerm eager env d E st o) := by
  apply step_of_runs; unfold unfoldFusedH
  refine rd_bind_appFn he fun hd hhd => ?_
  obtain ⟨X, hX⟩ := rd_view_some hhd
  refine rd_bind_view hX ?_
  generalize hGv : E.getAppFn = G at hhd
  have sG := rd_shape hX hhd
  cases X with
  | const n us =>
    obtain ⟨N, US, hN, hUS, rfl⟩ := sG
    refine rd_bind_findC hs hN fun o ho => ?_
    cases o with
    | none =>
      simp only at ho
      exact Runs.pure' hs (by simp only [FusedTerm]; unfold unfoldDefinition; rw [hGv]; simp [ho])
    | some c =>
      obtain ⟨ci, hci, hfind⟩ := ho
      have hdc := rd_decCI hci
      cases c with
      | defnInfo v x hint =>
        obtain ⟨cv, val, hcv, hx, rfl⟩ := hdc
        refine Runs.bind_read (fun _ _ h => (lsLen_ok.mp h).2) fun m hm => ?_
        obtain ⟨rfl, -⟩ := rd_lsLen_eq hUS hm
        have hl := rd_mapM_length (rd_decCV hcv).2.1
        by_cases hlen : US.length = v.lps.length
        · simp only [hlen, ↓reduceIte]
          have hcvr : Runs P env fe s₀ (askConstValH fe hd) (fun st r => ∃ cv val hint,
              env.find? N = some (.defnInfo cv val hint) ∧
                st.decodeE r = some (val.instantiateLevelParams cv.levelParams US)) :=
            askConstValH_runs fun τ hτ e => triple_iff_run.mp (constValAtFH_step rd_constValMiss τ hd N US (hτ hs) (by rw [e]; exact hhd) fun _ _ _ hf' => by
              rw [hfind] at hf'; cases hf'; exact hlen.trans hl.symm)
          refine Runs.bind hcvr fun w s₁ _ hs₁ x₁ hw₁ => ?_
          obtain ⟨cv', val', hint', hf', hw'⟩ := hw₁
          rw [hfind] at hf'; cases hf'
          refine Runs.bind_read (fun _ _ h => (rd_readS_ok.mp h).2) fun args hargs => ?_
          obtain ⟨l, hl', hdl⟩ := rd_appArgsAccS (decodeE_ext x₁ he) (acc := []) (As := []) rfl
          have := (rd_readS_ok.mp hargs).1; rw [hl'] at this; cases this
          have hu' : unfoldDefinition env E = some (Expr.mkAppN (val.instantiateLevelParams
              cv.levelParams US) (E.getAppArgs ++ [])) := by
            unfold unfoldDefinition; rw [hGv]; simp [hfind, hlen, hl]
          have hwE₂ := unfoldDefinition_WScoped henv hu' hw
          refine Runs.bind (fusedTermH_runs (eager := eager) hs₁ hw' hdl hwE₂)
            fun a s₂ _ hs₂ _ ha₂ => ?_
          obtain ⟨E', hE', hwE', himp⟩ := ha₂
          exact Runs.pure' hs₂ ⟨_, E', hu', hE', hwE', himp⟩
        · simp only [hlen, ↓reduceIte]
          exact Runs.pure' hs (by
            simp only [FusedTerm]; unfold unfoldDefinition; rw [hGv]; simp [hfind, hl, hlen])
      | _ =>
        simp only at hdc; rd_dest hdc
        exact Runs.pure' hs (by simp only [FusedTerm]; unfold unfoldDefinition; rw [hGv]; simp [hfind])
  | _ =>
    simp only at sG; rd_dest sG
    exact Runs.pure' hs (by simp only [FusedTerm]; unfold unfoldDefinition; rw [hGv])

/-- con-leche's `whnf` loop answers on `E₂` what it answers on a term with the same full `whnfCore` answers. -/
theorem whnfLoop_of_core {r : CoreFns} {d n : Nat} {E' E₂ v : Expr}
    (h : ∀ W, r.whnfCore false d E' = .ok W → r.whnfCore false d E₂ = .ok W)
    (hl : whnfLoop r env d n E' = .ok v) : whnfLoop r env d n E₂ = .ok v := by
  cases n with
  | zero => simp only [whnfLoop] at hl; cases hl
  | succ n =>
    cases hc : r.whnfCore false d E' with
    | error x => simp only [whnfLoop, whnfStep, hc, bind, Except.bind] at hl; cases hl
    | ok W => rw [WhnfL.wl_step (h W hc)]; rw [WhnfL.wl_step hc] at hl; exact hl

/-- The loop at every fuel, from every state (`whnfLoopH_spec_all`, the unfolding fused). -/
theorem whnfLoopFH_spec_all (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {d : Nat} (n : Nat) :
    ∀ {s₀ : RState} {e : H} {E : Expr}, KOKL P env fe s₀ → s₀.store.decodeE e = some E →
    Expr.WScoped d E →
    Step P env fe s₀ (whnfLoopFH k fe d n e) (fun r st => SimE (fun d' x => whnfLoop (R eager env) env d' n x) d E st r) := by
  induction n with
  | zero =>
    intro s₀ e E hs he hw
    exact step_of_runs Runs.throw'
  | succ n ih =>
    intro s₀ e E hs he hw
    apply step_of_runs
    simp only [whnfLoopFH]
    refine Runs.bind (triple_iff_run.mp (hk.whnfCore false s₀ d e E hs he hw))
      fun e₁ s₁ _ hs₁ hx₁ ⟨E₁, hE₁, hwE₁, hwc⟩ => ?_
    have hwc' : (R eager env).whnfCore false d E = .ok E₁ := hwc
    refine Runs.bind (runs_of_step (reduceNatH_spec hk hs₁ hE₁ hwE₁))
      fun o s₂ _ hs₂ hx₂ ⟨o', hrn, hos⟩ => ?_
    cases o with
    | some e₂ =>
      obtain ⟨V₂, hV₂, rfl, hwV₂⟩ := hos
      refine Runs.bind (runs_of_step (isLitH_spec hs₂ hV₂)) fun b s₃ _ hs₃ hx₃ hb => ?_
      subst hb
      cases hl : V₂.isLit with
      | true =>
        simp only [ite_true]
        refine Runs.pure' hs₃ ⟨V₂, decodeE_ext hx₃ hV₂, hwV₂, ?_⟩
        show whnfLoop (R eager env) env d (n + 1) E = _
        rw [WhnfL.wl_step hwc', hrn]; simp only [bind, Except.bind, hl, ite_true]; rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        refine (runs_of_step (ih hs₃ (decodeE_ext hx₃ hV₂) hwV₂)).mono
          fun st r _ ⟨v, hv, hwv, hl2⟩ => ⟨v, hv, hwv, ?_⟩
        show whnfLoop (R eager env) env d (n + 1) E = _
        rw [WhnfL.wl_step hwc', hrn]; simp only [bind, Except.bind, hl, Bool.false_eq_true, ite_false]; exact hl2
    | none =>
      cases hos
      refine Runs.bind (runs_of_step (unfoldFusedH_spec eager henv hs₂ (decodeE_ext hx₂ hE₁) hwE₁))
        fun o₂ s₃ _ hs₃ hx₃ hou => ?_
      cases o₂ with
      | some e₂ =>
        obtain ⟨V₂, E', hu, hE', hwE', himp⟩ := hou
        refine (runs_of_step (ih hs₃ hE' hwE')).mono
          fun st r _ ⟨v, hv, hwv, hl2⟩ => ⟨v, hv, hwv, ?_⟩
        show whnfLoop (R eager env) env d (n + 1) E = _
        rw [WhnfL.wl_step hwc', hrn]; simp only [bind, Except.bind, hu]
        exact whnfLoop_of_core (himp false) hl2
      | none =>
        refine Runs.pure' hs₃ ⟨E₁, decodeE_ext (hx₂.trans hx₃) hE₁, hwE₁, ?_⟩
        show whnfLoop (R eager env) env d (n + 1) E = _
        rw [WhnfL.wl_step hwc', hrn]
        simp only [bind, Except.bind, show unfoldDefinition env E₁ = none from hou]; rfl

/-- **The body of `whnf` with the fused unfolding meets the body's triple** (`whnfBodyH_spec`'s statement). -/
theorem whnfBodyFH_spec (henv : EnvWF env) :
    ∀ eager k, KnotSpec P env fe eager k →
      BodySpecS P env fe eager .whnf (whnfBodyFH fe eager k) := by
  intro eager k hk s₀ d i e hs hd hw
  have h := whnfLoopFH_spec_all hk henv RoundBudget.ownRounds hs hd hw
  refine triple_iff_run.mpr fun r s' hr => ?_
  obtain ⟨h1, h2, v, hv, hwv, hl⟩ := step_iff_run.mp h r s' hr
  obtain ⟨hv', hc⟩ := whnf_of_own (P := P) (st := s'.store) henv hw (Nat.le_refl _) hl
  exact ⟨h1, h2, ⟨v, hv, hwv, hv'⟩, hc⟩

theorem lazyDeltaStepFH_spec (hk : KnotSpec P env fe eager k) (henv : EnvWF env) {d : Nat} {a b : H}
    {A B : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A)
    (hb : s₀.store.decodeE b = some B) (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) :
    Step P env fe s₀ (lazyDeltaStepFH eager k fe d a b) (fun x st =>
      ∃ v, lazyDeltaStep .verified (R eager env) env d A B = .ok v ∧ DeltaSim d st x v) := by
  rw [step_iff_run]
  intro x s' hr
  simp only [lazyDeltaStepFH] at hr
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
      obtain ⟨hs₄, hx₄, hu⟩ := lazy_run (unfoldWhnfCH_spec hk henv hs₃ hb₃ hwb) hr₄
      cases o₂ with
      | none =>
        simp only [FusedSim] at hu
        simp only at hr
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
        exact ⟨hs₄, hx₀₂.trans (hx₃.trans hx₄), .unknown, by
          simp [lazyDeltaStep, hUA, hUB, hE, ho', hu, bind, Except.bind, pure, Except.pure], rfl⟩
      | some b₃ =>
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
      obtain ⟨hs₄, hx₄, hu⟩ := lazy_run (unfoldWhnfCH_spec hk henv hs₃ ha₃ hwa) hr₄
      cases o₂ with
      | none =>
        simp only [FusedSim] at hu
        simp only at hr
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
        exact ⟨hs₄, hx₀₂.trans (hx₃.trans hx₄), .unknown, by
          simp [lazyDeltaStep, hUA, hUB, hE, ho', hu, bind, Except.bind, pure, Except.pure], rfl⟩
      | some a₃ =>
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
      obtain ⟨hs₅, hx₅, hu⟩ := lazy_run (unfoldWhnfCH_spec hk henv hs₄ ha₄ hwa) hr₅
      cases o with
      | none =>
        simp only [FusedSim] at hu
        simp only at hr
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
        exact ⟨hs₅, hx₀₄.trans hx₅, .unknown, by
          simp [lazyDeltaStep, hUA, hUB, hlt₁, hu, pure, Except.pure], rfl⟩
      | some a₃ =>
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
      obtain ⟨hs₅, hx₅, hu⟩ := lazy_run (unfoldWhnfCH_spec hk henv hs₄ hb₄ hwb) hr₅
      cases o with
      | none =>
        simp only [FusedSim] at hu
        simp only at hr
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
        exact ⟨hs₅, hx₀₄.trans hx₅, .unknown, by
          simp [lazyDeltaStep, hUA, hUB, hlt₁, hlt₂, hu, pure, Except.pure], rfl⟩
      | some b₃ =>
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
        lazy_run (unfoldWhnfCH_spec hk henv hs₆ (decodeE_ext hx₆ ha₅) hwa) hr₇
      cases o₁ with
      | none =>
        simp only [FusedSim] at hu₁
        simp only at hr
        obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
        exact ⟨hs₇, hx₀₆.trans hx₇, .unknown, by rw [hpre, hu₁]; rfl, rfl⟩
      | some a₃ =>
        obtain ⟨A₂, A₃, hu₁', hop₁, hA₃, hwA₃⟩ := hu₁
        simp only at hr
        obtain ⟨o₂, s₈, hr₈, hr⟩ := RM.bind_ok.mp hr
        obtain ⟨hs₈, hx₈, hu₂⟩ :=
          lazy_run (unfoldWhnfCH_spec hk henv hs₇ (decodeE_ext (hx₆.trans hx₇) hb₅) hwb) hr₈
        have hx₀₈ := hx₀₆.trans (hx₇.trans hx₈)
        cases o₂ with
        | none =>
          simp only [FusedSim] at hu₂
          simp only at hr
          obtain ⟨rfl, rfl⟩ := RM.pure_ok.mp hr
          exact ⟨hs₈, hx₀₈, .unknown, by rw [hpre, hu₁', hu₂]; rfl, rfl⟩
        | some b₃ =>
          obtain ⟨B₂, B₃, hu₂', hop₂, hB₃, hwB₃⟩ := hu₂
          simp only at hr
          obtain ⟨hs', hx', v, hv, hsim⟩ :=
            lazy_run (deltaQuickH_spec hk henv hs₈ (decodeE_ext hx₈ hA₃) hB₃ hwA₃ hwB₃) hr
          exact ⟨hs', hx₀₈.trans hx', v, by
            rw [hpre, hu₁', hu₂']
            simp only [hop₁, hop₂, bind, Except.bind]
            exact hv, hsim⟩

end ConLecheX86.Link.M3c
