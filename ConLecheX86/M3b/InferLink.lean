-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
module
public import ConLecheX86.M3b.Spine
public import ConLecheX86.M3b.Binders
public import ConLecheX86.M3b.Leaves
public import ConLecheX86.M3b.InferPure

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model Std.WP
open scoped Lean.Order

variable {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH}

/-! ## The run-form arm theorems -/

/-- **L-RED, full-grade inference arm, run form.** The working model's `inferBodyH` on a record
satisfying the knot hypothesis returns the handle of con-leche's pure `inferBody` over the pure knot,
or stops. -/
theorem inferBodyH_sim (henv : EnvWF env) (hI : IfaceOK P env fe) (hJ : ProjIfaceOK P env fe)
    (hk : KnotSpec P env fe eager k) :
    BodyRuns P env fe (inferBodyH k fe)
      (fun d e => inferBody (pureFns .verified eager env) env d e) := by
  intro s₀ d i e hs hd hw
  have hr := hk.toRec
  have hd0 := hd
  have hw0 := hw
  cases e with
  | app F A =>
    obtain ⟨f, a, hv, -, -, -, -⟩ := decodeE_app_inv hd
    unfold inferBodyH
    refine Runs.viewE_at hv ?_
    refine Runs.bind (hI.getAppFnH hs hd0) (fun h s₁ _ hs₁ hx₁ hh => ?_)
    refine Runs.bind (hI.getAppArgsH hs₁ (decodeE_ext hx₁ hd0)) (fun args s₂ _ hs₂ hx₂ hargs => ?_)
    refine Runs.bind (hr.infer s₂ d h _ hs₂ (decodeE_ext hx₂ hh) (Expr.WScoped.getAppFn hw0))
      (fun tf s₃ _ hs₃ hx₃ htf => ?_)
    obtain ⟨TF, hTF, hwTF, hopTF⟩ := htf
    refine (inferSpineH_sim henv hI hr args _ tf TF #[] [] s₃ hs₃ hTF (by simp)
      (map_decodeE_ext hx₃ hargs) (by simpa [Expr.instantiateList_nil] using hwTF) (by simp)
      (Expr.WScoped.getAppArgs hw0)).mono (fun st res _ hres => ?_)
    obtain ⟨v, hv, hwv, hop⟩ := hres
    exact ⟨v, hv, hwv, inferSpine_sound_body d F A v (by rw [hopTF]; exact hop)⟩
  | forallE Ty B =>
    obtain ⟨ty, b, hv, -, -, hTy, hB⟩ := decodeE_forallE_inv hd
    rw [Expr.WScoped] at hw; obtain ⟨hwTy, hwB⟩ := hw
    unfold inferBodyH
    refine Runs.viewE_at hv ?_
    refine Runs.bind (hr.infer s₀ d ty Ty hs hTy hwTy) (fun tty s₁ _ hs₁ hx₁ hT => ?_)
    obtain ⟨TTY, hTTY, hwT, hopT⟩ := hT
    refine Runs.bind (hr.whnf s₁ d tty TTY hs₁ hTTY hwT) (fun wt s₂ _ hs₂ hx₂ hW => ?_)
    obtain ⟨W, hW, -, hopW⟩ := hW
    refine Runs.viewE_bind (fun w hvw => ?_)
    have hdw := decodeE_of_view hs₂.wf hvw
    have hx₀₂ := hx₁.trans hx₂
    cases w
    case sort u =>
      simp only at hdw; rw [hdw] at hW
      obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.mp hW
      refine Runs.withOpen henv hs₂ (decodeE_ext hx₀₂ hTy) hwTy (fun fv s₃ hO => inferPisH_tail henv hI hr hO.ok
        (hO.keep hs₂.wf (decodeE_ext hx₀₂ hB) hwB) (hO.keep hs₂.wf (decodeE_ext hx₀₂ hTy) hwTy) hO.var (hO.keepL hU) hwTy hwB) ?_
      rintro st res - ⟨v, hv, hwv, hop⟩ hback
      exact ⟨v, hback _ _ hv hwv, hwv, inferBody_forallE hopT hopW hop⟩
    all_goals exact Runs.failE'
  | lam Ty B =>
    obtain ⟨ty, b, hv, -, -, hTy, hB⟩ := decodeE_lam_inv hd
    rw [Expr.WScoped] at hw; obtain ⟨hwTy, hwB⟩ := hw
    unfold inferBodyH
    refine Runs.viewE_at hv ?_
    refine Runs.bind (hr.infer s₀ d ty Ty hs hTy hwTy) (fun tty s₁ _ hs₁ hx₁ hT => ?_)
    obtain ⟨TTY, hTTY, hwT, hopT⟩ := hT
    refine Runs.bind (hr.whnf s₁ d tty TTY hs₁ hTTY hwT) (fun wt s₂ _ hs₂ hx₂ hW => ?_)
    obtain ⟨W, hW, -, hopW⟩ := hW
    refine Runs.viewE_bind (fun w hvw => ?_)
    have hdw := decodeE_of_view hs₂.wf hvw
    have hx₀₂ := hx₁.trans hx₂
    cases w
    case sort u =>
      simp only at hdw; rw [hdw] at hW
      obtain ⟨U, -, rfl⟩ := Option.map_eq_some_iff.mp hW
      refine Runs.withOpen henv hs₂ (decodeE_ext hx₀₂ hTy) hwTy (fun fv s₃ hO => inferLamsH_tail henv hI hr hO.ok
        (hO.keep hs₂.wf (decodeE_ext hx₀₂ hB) hwB) (hO.keep hs₂.wf (decodeE_ext hx₀₂ hTy) hwTy) hO.var hO.nest hwTy hwB) ?_
      rintro st res - ⟨v, hv, hwv, hop⟩ hback
      exact ⟨v, hback _ _ hv hwv, hwv, inferBody_lam hopT hopW hop⟩
    all_goals exact Runs.failE'
  | _ =>
    exact inferBodyH_leaves henv hI hJ (RenLaw.pure henv) hr hs hd hw (by intros; simp) (by intros; simp) (by intros; simp)

/-- The opened body of a binder is scoped one deeper. -/
theorem wscoped_open {d : Nat} {ty b : Expr} (hty : Expr.WScoped d ty) (hb : Expr.WScoped d b) :
    Expr.WScoped (d + 1) (b.instantiate1 (.fvar d ty)) := by
  refine Expr.WScoped.instantiate1_gen ?_ 0 (Expr.WScoped.mono (Nat.le_succ d) hb)
  rw [Expr.WScoped]; exact ⟨Nat.lt_succ_self d, hty⟩

theorem inferBodyIOH_sim (henv : EnvWF env) (hI : IfaceOK P env fe) (hJ : ProjIfaceOK P env fe)
    (hk : KnotSpec P env fe eager k) :
    BodyRuns P env fe (inferBodyIOH k fe)
      (fun d e => inferBodyIO (CoreFns.ioView (pureFns .verified eager env)) env d e) := by
  intro s₀ d i e hs hd hw
  have hr := hk.toRec
  have hd0 := hd
  have hw0 := hw
  have rest : (∀ f a, e ≠ .app f a) → (∀ t b, e ≠ .forallE t b) → (∀ t b, e ≠ .lam t b) →
      (∀ t v b, e ≠ .letE t v b) →
      Runs P env fe s₀ (inferBodyH k.ioView fe d i)
        (SimE (fun d e => inferBodyIO (CoreFns.ioView (pureFns .verified eager env)) env d e) d e) := by
    intro h1 h2 h3 h4
    refine (inferBodyH_leaves henv hI hJ (RenLaw.pure henv).ioView hr.ioView hs hd hw h1 h2 h3).mono (fun st res _ hres => ?_)
    obtain ⟨v, hv, hwv, hop⟩ := hres
    exact ⟨v, hv, hwv, (inferBodyIO_eq_inferBody_ioView e h1 h2 h3 h4).trans hop⟩
  cases e with
  | app F A =>
    obtain ⟨f, a, hv, -, -, -, -⟩ := decodeE_app_inv hd
    unfold inferBodyIOH
    refine Runs.viewE_at hv ?_
    refine Runs.bind (hI.getAppFnH hs hd0) (fun h s₁ _ hs₁ hx₁ hh => ?_)
    refine Runs.bind (hI.getAppArgsH hs₁ (decodeE_ext hx₁ hd0)) (fun args s₂ _ hs₂ hx₂ hargs => ?_)
    refine Runs.bind (hr.inferIO s₂ d h _ hs₂ (decodeE_ext hx₂ hh) (Expr.WScoped.getAppFn hw0))
      (fun tf s₃ _ hs₃ hx₃ htf => ?_)
    obtain ⟨TF, hTF, hwTF, hopTF⟩ := htf
    refine (inferSpineIOH_sim henv hI hr args _ tf TF #[] [] s₃ hs₃ hTF (by simp)
      (map_decodeE_ext hx₃ hargs) (by simpa [Expr.instantiateList_nil] using hwTF) (by simp)
      (Expr.WScoped.getAppArgs hw0)).mono (fun st res _ hres => ?_)
    obtain ⟨v, hv, hwv, hop⟩ := hres
    exact ⟨v, hv, hwv, inferSpineIO_sound_body d F A v (by rw [hopTF]; exact hop)⟩
  | forallE Ty B =>
    obtain ⟨ty, b, hv, -, -, hTy, hB⟩ := decodeE_forallE_inv hd
    rw [Expr.WScoped] at hw; obtain ⟨hwTy, hwB⟩ := hw
    unfold inferBodyIOH
    refine Runs.viewE_at hv ?_
    refine Runs.bind (hr.inferIO s₀ d ty Ty hs hTy hwTy) (fun tty s₁ _ hs₁ hx₁ hT => ?_)
    obtain ⟨TTY, hTTY, hwT, hopT⟩ := hT
    refine Runs.bind (hr.whnf s₁ d tty TTY hs₁ hTTY hwT) (fun wt s₂ _ hs₂ hx₂ hW => ?_)
    obtain ⟨W, hW, -, hopW⟩ := hW
    refine Runs.viewE_bind (fun w hvw => ?_)
    have hdw := decodeE_of_view hs₂.wf hvw
    have hx₀₂ := hx₁.trans hx₂
    cases w
    case sort u =>
      simp only at hdw; rw [hdw] at hW
      obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.mp hW
      have hbody : Runs P env fe s₂ (withOpen d ty fun fv => do
          let ob ← inst1H b fv
          let bt ← k.inferIO (d + 1) ob
          ensureSortH k (d + 1) bt) (fun st vh => ∃ BT V, st.decodeL vh = some V ∧
            (CoreFns.ioView (pureFns .verified eager env)).inferIO (d + 1) (B.instantiate1 (.fvar d Ty)) = .ok BT ∧
            ensureSort (CoreFns.ioView (pureFns .verified eager env)) env (d + 1) BT = .ok V) := by
        refine Runs.withOpen henv hs₂ (decodeE_ext hx₀₂ hTy) hwTy (Q' := fun st vh => ∃ BT V, st.decodeL vh = some V ∧
            (CoreFns.ioView (pureFns .verified eager env)).inferIO (d + 1) (B.instantiate1 (.fvar d Ty)) = .ok BT ∧
            ensureSort (CoreFns.ioView (pureFns .verified eager env)) env (d + 1) BT = .ok V) (fun fv s₃ hO => ?_) ?_
        · refine Runs.bind (hI.inst1H hO.ok (hO.keep hs₂.wf (decodeE_ext hx₀₂ hB) hwB) hO.var) (fun ob s₄ _ hs₄ hx₄ hob => ?_)
          refine Runs.bind (hr.inferIO s₄ (d + 1) ob _ hs₄ hob (wscoped_open hwTy hwB))
            (fun bt s₅ _ hs₅ hx₅ hBT => ?_)
          obtain ⟨BT, hBT, hwBT, hopBT⟩ := hBT
          exact (ensureSortH_runs hr hs₅ hBT hwBT).mono fun st vh _ ⟨V, hV, hopV⟩ => ⟨BT, V, hV, hopBT, hopV⟩
        · rintro st vh - ⟨BT, V, hV, h1, h2⟩ -
          exact ⟨BT, V, by rw [decodeL_withCtx]; exact hV, h1, h2⟩
      refine Runs.bind hbody (fun vh s₆ _ hs₆ hx₆ hV => ?_)
      obtain ⟨BT, V, hV, hopBT, hopV⟩ := hV
      refine Runs.bind (mkL_imax_runs hI hs₆ (decodeL_ext hx₆ hU) hV)
        (fun iu s₇ _ hs₇ _ hiu => ?_)
      refine (mkE_sort_runs hI hs₇ hiu).mono (fun st res _ hres => ⟨_, hres, ?_, ?_⟩)
      · rw [Expr.WScoped]; trivial
      · exact inferBodyIO_forallE hopT hopW hopBT hopV
    all_goals exact Runs.failE'
  | lam Ty B =>
    obtain ⟨ty, b, hv, -, -, hTy, hB⟩ := decodeE_lam_inv hd
    rw [Expr.WScoped] at hw; obtain ⟨hwTy, hwB⟩ := hw
    unfold inferBodyIOH
    refine Runs.viewE_at hv ?_
    have hbody : Runs P env fe s₀ (withOpen d ty fun fv => do
        let ob ← inst1H b fv
        let bt ← k.inferIO (d + 1) ob
        closeH d [fv] bt) (fun st ba => ∃ BT, st.decodeE ba = some (BT.abstract1 d) ∧ Expr.WScoped (d + 1) BT ∧
          (CoreFns.ioView (pureFns .verified eager env)).inferIO (d + 1) (B.instantiate1 (.fvar d Ty)) = .ok BT) := by
      refine Runs.withOpen henv hs hTy hwTy (Q' := fun st ba => ∃ BT, st.decodeE ba = some (BT.abstract1 d) ∧ Expr.WScoped (d + 1) BT ∧
          (CoreFns.ioView (pureFns .verified eager env)).inferIO (d + 1) (B.instantiate1 (.fvar d Ty)) = .ok BT) (fun fv s₁ hO => ?_) ?_
      · refine Runs.bind (hI.inst1H hO.ok (hO.keep hs.wf hB hwB) hO.var) (fun ob s₂ _ hs₂ hx₂ hob => ?_)
        refine Runs.bind (hr.inferIO s₂ (d + 1) ob _ hs₂ hob (wscoped_open hwTy hwB))
          (fun bt s₃ _ hs₃ hx₃ hBT => ?_)
        obtain ⟨BT, hBT, hwBT, hopBT⟩ := hBT
        refine (Runs.closeH hs₃ (hO.nest.ext (hx₂.trans hx₃)) hBT).mono fun st ba _ hba => ⟨BT, ?_, hwBT, hopBT⟩
        rw [hba]; exact congrArg some (abstractRange_one BT d 0)
      · rintro st ba - ⟨BT, h1, h2, h3⟩ hback
        exact ⟨BT, hback _ _ h1 (ConLeche.WScoped.abstract1 _ h2), h2, h3⟩
    refine Runs.bind hbody (fun ba s₄ _ hs₄ hx₀₄ hba => ?_)
    obtain ⟨BT, hba, hwBT, hopBT⟩ := hba
    refine (mkE_forallE_runs hI hs₄ (decodeE_ext hx₀₄ hTy) hba).mono
      (fun st res _ hres => ⟨_, hres, ?_, inferBodyIO_lam hopBT⟩)
    rw [Expr.WScoped]; exact ⟨hwTy, ConLeche.WScoped.abstract1 _ hwBT⟩
  | letE Ty V B =>
    obtain ⟨ty, v, b, hv, -, -, -, hTy, hV, hB⟩ := decodeE_letE_inv hd
    rw [Expr.WScoped] at hw; obtain ⟨-, hwV, hwB⟩ := hw
    unfold inferBodyIOH
    refine Runs.viewE_at hv ?_
    refine Runs.bind (hI.inst1H hs hB hV) (fun ob s₁ _ hs₁ _ hob => ?_)
    refine (hr.inferIO s₁ d ob _ hs₁ hob (Expr.WScoped.instantiate1_gen hwV 0 hwB)).mono
      (fun st res _ hres => ?_)
    obtain ⟨W, hW, hwW, hopW⟩ := hres
    exact ⟨W, hW, hwW, inferBodyIO_letE hopW⟩
  | bvar _ =>
    unfold inferBodyIOH; refine Runs.viewE_at (decodeE_bvar_inv hd) ?_
    exact rest (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | fvar _ _ =>
    obtain ⟨_, _, -, hv, -, -⟩ := decodeE_fvar_inv hd
    unfold inferBodyIOH; refine Runs.viewE_at hv ?_
    exact rest (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | sort _ =>
    obtain ⟨_, hv, -, -⟩ := decodeE_sort_inv hd
    unfold inferBodyIOH; refine Runs.viewE_at hv ?_
    exact rest (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | const _ _ =>
    obtain ⟨_, _, hv, -⟩ := decodeE_const_inv hd
    unfold inferBodyIOH; refine Runs.viewE_at hv ?_
    exact rest (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | lit l =>
    cases l with
    | natVal _ =>
      unfold inferBodyIOH; refine Runs.viewE_at (decodeE_natLit_inv hd) ?_
      exact rest (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
    | strVal _ =>
      obtain ⟨_, hv, -⟩ := decodeE_strLit_inv hd
      unfold inferBodyIOH; refine Runs.viewE_at hv ?_
      exact rest (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
    | byteArrayVal _ =>
      obtain ⟨_, hv, -⟩ := decodeE_byteLit_inv hd
      unfold inferBodyIOH; refine Runs.viewE_at hv ?_
      exact rest (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  | proj _ _ _ =>
    obtain ⟨_, _, hv, -⟩ := decodeE_proj_inv hd
    unfold inferBodyIOH; refine Runs.viewE_at hv ?_
    exact rest (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

/-- **`BodiesOK.infer` for M3b's body** (con-leche `inferBodyC_spec` with `inferTypeCore_unfold`). -/
theorem inferB_ok (henv : EnvWF env) (hI : IfaceOK P env fe) (hJ : ProjIfaceOK P env fe) :
    ∀ eager k, KnotSpec P env fe eager k →
    BodySpec P env fe (inferB fe eager k) (inferTypeCore .verified eager env) := by
  intro eager k hk
  have h := inferBodyH_sim henv hI hJ hk
  refine bodySpec_of_runs ?_
  intro s₀ d i e hs hd hw r s' hr
  obtain ⟨h1, h2, v, hv, hwv, hop⟩ := h s₀ d i e hs hd hw r s' hr
  exact ⟨h1, h2, v, hv, hwv, by rw [inferTypeCore_unfold]; exact hop⟩

/-- **`BodiesOK.inferIO` for M3b's io body** (con-leche `inferBodyIOC_spec` with `inferTypeIO_unfold`). -/
theorem inferIOB_ok (henv : EnvWF env) (hI : IfaceOK P env fe) (hJ : ProjIfaceOK P env fe) :
    ∀ eager k, KnotSpec P env fe eager k →
    BodySpec P env fe (inferIOB fe eager k) (inferTypeIO .verified eager env) := by
  intro eager k hk
  have h := inferBodyIOH_sim henv hI hJ hk
  refine bodySpec_of_runs ?_
  intro s₀ d i e hs hd hw r s' hr
  obtain ⟨h1, h2, v, hv, hwv, hop⟩ := h s₀ d i e hs hd hw r s' hr
  exact ⟨h1, h2, v, hv, hwv, by rw [inferTypeIO_unfold]; exact hop⟩

end ConLecheX86.Link
