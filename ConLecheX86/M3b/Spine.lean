-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
module

public import ConLecheX86.M3b.SpineLemmas

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

variable {P env : Env} {fe : EnvV} {k : KnotH} {r : CoreFns}

/-- **The full-grade spine walk** (CoreC `inferSpineI`) against `inferSpine r`. -/
theorem inferSpineH_sim (_henv : EnvWF env) (hI : IfaceOK P env fe) (hk : RecSpec P env fe k r)
    {d : Nat} :
    ∀ (args : List H) (argsE : List Expr) (ty : H) (tyE : Expr) (acc : Array H) (accE : List Expr)
      (s₀ : RState), KOKL P env fe s₀ →
      s₀.store.decodeE ty = some tyE → acc.toList.map s₀.store.decodeE = accE.map some →
      args.map s₀.store.decodeE = argsE.map some →
      Expr.WScoped d (tyE.instantiateList accE.reverse) → (∀ a ∈ accE, Expr.WScoped d a) →
      (∀ a ∈ argsE, Expr.WScoped d a) →
      Runs P env fe s₀ (inferSpineH k fe d ty acc args)
        (fun st res => ∃ v, st.decodeE res = some v ∧ Expr.WScoped d v ∧
          inferSpine r d tyE accE.reverse argsE = .ok v) := by
  intro args
  induction args with
  | nil =>
    intro argsE ty tyE acc accE s₀ hs hty hacc hargs hwty _ _
    cases argsE with
    | cons _ _ => simp at hargs
    | nil =>
      rw [inferSpineH.eq_1]
      refine (hI.instListRevH hs hty hacc).mono ?_
      intro st res _ hres
      exact ⟨_, hres, hwty, by rw [inferSpine_nil]; rfl⟩
  | cons a rest ih =>
    intro argsE ty tyE acc accE s₀ hs hty hacc hargs hwty hwacc hwargs
    cases argsE with
    | nil => simp at hargs
    | cons aE restE =>
      simp only [List.map_cons, List.cons.injEq] at hargs
      obtain ⟨haE, hrest⟩ := hargs
      have hwa : Expr.WScoped d aE := hwargs aE (by simp)
      have hwrest : ∀ x ∈ restE, Expr.WScoped d x := fun x hx => hwargs x (by simp [hx])
      rw [inferSpineH.eq_2]
      refine Runs.bind_read (fun _ _ h => (viewE_ok.mp h).2) ?_
      intro v hv0
      have hv := (viewE_ok.mp hv0).1
      clear hv0
      split
      ·
        rename_i dom body
        have hd := decodeE_of_view hs.wf hv
        simp only at hd
        rw [hty] at hd
        obtain ⟨domE, bodyE, hdom, hbody, rfl⟩ := opt2_eq_some.mp hd.symm
        rw [instList_forallE, wscoped_forallE_iff] at hwty
        refine Runs.bind (hI.instListRevH hs hdom hacc) ?_
        intro dom' s₁ _ hs₁ hx₁ hdom'
        refine Runs.bind (hk.infer s₁ d a aE hs₁ (decodeE_ext hx₁ haE) hwa) ?_
        rintro ta s₂ _ hs₂ hx₂ ⟨TA, hTA, hwTA, hinf⟩
        refine Runs.bind (defeqArgH_runs hI hk hs₂ (decodeE_ext (hx₁.trans hx₂) haE) hTA
          (decodeE_ext hx₂ hdom') hwTA hwty.1) ?_
        intro b s₃ _ hs₃ hx₃ hdef
        refine Runs.if_stop (fun _ _ => failE_bind_not_ok) ?_
        intro hb
        subst hb
        have hx03 := (hx₁.trans hx₂).trans hx₃
        refine (ih restE body bodyE (acc.push a) (accE ++ [aE]) s₃ hs₃ (decodeE_ext hx03 hbody) ?_
          (map_decodeE_ext hx03 hrest) ?_ ?_ hwrest).mono ?_
        · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
          rw [map_decodeE_ext hx03 hacc, decodeE_ext hx03 haE]
        · rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
            Expr.instantiateList_cons]
          exact Expr.WScoped.instantiate1_gen hwa 0 hwty.2
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hwacc x hx
          · rw [List.mem_singleton.mp hx]; exact hwa
        · rintro st res _ ⟨w, hw, hww, hpure⟩
          refine ⟨w, hw, hww, ?_⟩
          rw [inferSpine_pi_step' hinf hdef]
          rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at hpure
          exact hpure
      ·
        rename_i hne
        have hneE : ∀ p q, tyE ≠ .forallE p q := by
          rintro p q rfl
          obtain ⟨_, _, hv', _⟩ := decodeE_forallE_inv hty
          rw [hv] at hv'
          cases hv'
          exact hne _ _ rfl
        refine Runs.bind (hI.instListRevH hs hty hacc) ?_
        intro ty' s₁ _ hs₁ hx₁ hty'
        refine Runs.bind (hk.whnf s₁ d ty' _ hs₁ hty' hwty) ?_
        rintro w s₂ _ hs₂ hx₂ ⟨W, hW, hwW, hwh⟩
        refine Runs.bind_read (fun _ _ h => (viewE_ok.mp h).2) ?_
        intro vw hvw0
        have hvw := (viewE_ok.mp hvw0).1
        clear hvw0
        split
        · rename_i dom body
          have hd := decodeE_of_view hs₂.wf hvw
          simp only at hd
          rw [hW] at hd
          obtain ⟨domE, bodyE, hdom, hbody, rfl⟩ := opt2_eq_some.mp hd.symm
          rw [wscoped_forallE_iff] at hwW
          have hx02 := hx₁.trans hx₂
          refine Runs.bind (hk.infer s₂ d a aE hs₂ (decodeE_ext hx02 haE) hwa) ?_
          rintro ta s₃ _ hs₃ hx₃ ⟨TA, hTA, hwTA, hinf⟩
          refine Runs.bind (defeqArgH_runs hI hk hs₃ (decodeE_ext (hx02.trans hx₃) haE) hTA
            (decodeE_ext hx₃ hdom) hwTA hwW.1) ?_
          intro b s₄ _ hs₄ hx₄ hdef
          refine Runs.if_stop (fun _ _ => failE_bind_not_ok) ?_
          intro hb
          subst hb
          have hx04 := (hx02.trans hx₃).trans hx₄
          refine (ih restE body bodyE #[a] [aE] s₄ hs₄ (decodeE_ext (hx₃.trans hx₄) hbody) ?_
            (map_decodeE_ext hx04 hrest) ?_ ?_ hwrest).mono ?_
          · simp [decodeE_ext hx04 haE]
          · rw [List.reverse_singleton, instList_single]
            exact Expr.WScoped.instantiate1_gen hwa 0 hwW.2
          · intro x hx
            rw [List.mem_singleton.mp hx]; exact hwa
          · rintro st res _ ⟨w', hw', hww', hpure⟩
            refine ⟨w', hw', hww', ?_⟩
            rw [inferSpine_whnf_step' hneE hwh hinf hdef]
            rw [List.reverse_singleton] at hpure
            exact hpure
        · exact Runs.failE'

/-- **The io spine walk** (CoreC `inferSpineIOI`) against `inferSpineIO r`. -/
theorem inferSpineIOH_sim (_henv : EnvWF env) (hI : IfaceOK P env fe) (hk : RecSpec P env fe k r)
    {d : Nat} :
    ∀ (args : List H) (argsE : List Expr) (ty : H) (tyE : Expr) (acc : Array H) (accE : List Expr)
      (s₀ : RState), KOKL P env fe s₀ →
      s₀.store.decodeE ty = some tyE → acc.toList.map s₀.store.decodeE = accE.map some →
      args.map s₀.store.decodeE = argsE.map some →
      Expr.WScoped d (tyE.instantiateList accE.reverse) → (∀ a ∈ accE, Expr.WScoped d a) →
      (∀ a ∈ argsE, Expr.WScoped d a) →
      Runs P env fe s₀ (inferSpineIOH k d ty acc args)
        (fun st res => ∃ v, st.decodeE res = some v ∧ Expr.WScoped d v ∧
          inferSpineIO r d tyE accE.reverse argsE = .ok v) := by
  intro args
  induction args with
  | nil =>
    intro argsE ty tyE acc accE s₀ hs hty hacc hargs hwty _ _
    cases argsE with
    | cons _ _ => simp at hargs
    | nil =>
      rw [inferSpineIOH.eq_1]
      refine (hI.instListRevH hs hty hacc).mono ?_
      intro st res _ hres
      exact ⟨_, hres, hwty, by rw [inferSpineIO_nil]; rfl⟩
  | cons a rest ih =>
    intro argsE ty tyE acc accE s₀ hs hty hacc hargs hwty hwacc hwargs
    cases argsE with
    | nil => simp at hargs
    | cons aE restE =>
      simp only [List.map_cons, List.cons.injEq] at hargs
      obtain ⟨haE, hrest⟩ := hargs
      have hwa : Expr.WScoped d aE := hwargs aE (by simp)
      have hwrest : ∀ x ∈ restE, Expr.WScoped d x := fun x hx => hwargs x (by simp [hx])
      rw [inferSpineIOH.eq_2]
      refine Runs.bind_read (fun _ _ h => (viewE_ok.mp h).2) ?_
      intro v hv0
      have hv := (viewE_ok.mp hv0).1
      clear hv0
      split
      ·
        rename_i dom body
        have hd := decodeE_of_view hs.wf hv
        simp only at hd
        rw [hty] at hd
        obtain ⟨domE, bodyE, hdom, hbody, rfl⟩ := opt2_eq_some.mp hd.symm
        rw [instList_forallE, wscoped_forallE_iff] at hwty
        refine (ih restE body bodyE (acc.push a) (accE ++ [aE]) s₀ hs hbody ?_ hrest ?_ ?_
          hwrest).mono ?_
        · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
          rw [hacc, haE]
        · rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
            Expr.instantiateList_cons]
          exact Expr.WScoped.instantiate1_gen hwa 0 hwty.2
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hwacc x hx
          · rw [List.mem_singleton.mp hx]; exact hwa
        · rintro st res _ ⟨w, hw, hww, hpure⟩
          refine ⟨w, hw, hww, ?_⟩
          rw [inferSpineIO_pi]
          unfold inferSpineIOPi
          rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at hpure
          exact hpure
      ·
        rename_i hne
        have hneE : ∀ p q, tyE ≠ .forallE p q := by
          rintro p q rfl
          obtain ⟨_, _, hv', _⟩ := decodeE_forallE_inv hty
          rw [hv] at hv'
          cases hv'
          exact hne _ _ rfl
        refine Runs.bind (hI.instListRevH hs hty hacc) ?_
        intro ty' s₁ _ hs₁ hx₁ hty'
        refine Runs.bind (hk.whnf s₁ d ty' _ hs₁ hty' hwty) ?_
        rintro w s₂ _ hs₂ hx₂ ⟨W, hW, hwW, hwh⟩
        refine Runs.bind_read (fun _ _ h => (viewE_ok.mp h).2) ?_
        intro vw hvw0
        have hvw := (viewE_ok.mp hvw0).1
        clear hvw0
        split
        · rename_i dom body
          have hd := decodeE_of_view hs₂.wf hvw
          simp only at hd
          rw [hW] at hd
          obtain ⟨domE, bodyE, hdom, hbody, rfl⟩ := opt2_eq_some.mp hd.symm
          rw [wscoped_forallE_iff] at hwW
          have hx02 := hx₁.trans hx₂
          refine (ih restE body bodyE #[a] [aE] s₂ hs₂ hbody ?_
            (map_decodeE_ext hx02 hrest) ?_ ?_ hwrest).mono ?_
          · simp [decodeE_ext hx02 haE]
          · rw [List.reverse_singleton, instList_single]
            exact Expr.WScoped.instantiate1_gen hwa 0 hwW.2
          · intro x hx
            rw [List.mem_singleton.mp hx]; exact hwa
          · rintro st res _ ⟨w', hw', hww', hpure⟩
            refine ⟨w', hw', hww', ?_⟩
            rw [inferSpineIO_whnf_step' hneE hwh]
            rw [List.reverse_singleton] at hpure
            exact hpure
        · exact Runs.failE'

end ConLecheX86.Link
