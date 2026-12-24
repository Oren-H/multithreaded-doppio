-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
module
public import ConLecheX86.M3b.Hyp
public import ConLecheX86.M3b.BindersLemmas
public import ConLeche.Verify.BinderLoop
public import ConLeche.Verify.InferLeaves

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

variable {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH}

set_option linter.unusedVariables false in
/-- The ∀ telescope against `inferBody`'s ∀ tail. The proof does
not read `henv` (the answer is a sort) nor `hty` (the domain reaches the loop through the fvar's
annotation); both are kept so that the two telescope theorems take what `inferBodyH`'s clauses hold. -/
theorem inferPisH_tail (henv : EnvWF env) (hI : IfaceOK P env fe)
    (hk : RecSpec P env fe k (pureFns CheckMode.verified eager env)) {d fuel : Nat}
    {b ty fv u : H} {bE tyE : Expr} {uL : Level} {s₀ : RState} (hs : KOKL P env fe s₀)
    (hb : s₀.store.decodeE b = some bE) (hty : s₀.store.decodeE ty = some tyE)
    (hfv : s₀.store.decodeE fv = some (.fvar d tyE)) (hu : s₀.store.decodeL u = some uL)
    (hwty : Expr.WScoped d tyE) (hwb : Expr.WScoped d bE) :
    Runs P env fe s₀ (inferPisH k d fuel b 1 #[fv] [u])
      (fun st res => ∃ v', st.decodeE res = some v' ∧ Expr.WScoped d v' ∧
        (do
          let v ← ensureSort (pureFns CheckMode.verified eager env) env (d + 1)
            (← (pureFns CheckMode.verified eager env).infer (d + 1) (bE.instantiate1 (.fvar d tyE)))
          pure (Expr.sort (.imax uL v))) = .ok v') := by
  have hwopen : Expr.WScoped (d + 1) (bE.instantiateList [Expr.fvar d tyE].reverse) := by
    rw [List.reverse_singleton, instList_single]
    exact Expr.WScoped.instantiate1 hwty 0 hwb
  refine (inferPisH_loop henv hI hk fuel (n := 1) (fvs := #[fv]) (stk := [u]) (FV := [Expr.fvar d tyE])
    (STK := [uL]) hs hb (by simp [hfv]) (by simp [hu]) hwopen hwb (by simp [Expr.WScoped, hwty])).mono ?_
  rintro st res - ⟨v, hv, -, hp⟩
  rw [List.reverse_singleton] at hp
  have hchain := inferPis_sound fuel bE 1 [Expr.fvar d tyE] [uL] v rfl (Nat.le_refl 1) hp
  rw [instList_single] at hchain
  have hX : (do
      let v ← ensureSort (pureFns CheckMode.verified eager env) env (d + 1)
        (← (pureFns CheckMode.verified eager env).infer (d + 1) (bE.instantiate1 (.fvar d tyE)))
      pure (Expr.sort (.imax uL v))) = .ok v := hchain
  refine ⟨v, hv, ?_, hX⟩
  obtain ⟨bt, -, hF⟩ := bind_okB hX
  obtain ⟨w, -, hF⟩ := bind_okB hF
  injection hF with hres
  subst hres
  simp [Expr.WScoped]

/-- The λ telescope against `inferBody`'s λ tail. -/
theorem inferLamsH_tail (henv : EnvWF env) (hI : IfaceOK P env fe)
    (hk : RecSpec P env fe k (pureFns CheckMode.verified eager env)) {d fuel : Nat}
    {b ty fv : H} {bE tyE : Expr} {s₀ : RState} (hs : KOKL P env fe s₀)
    (hb : s₀.store.decodeE b = some bE) (hty : s₀.store.decodeE ty = some tyE)
    (hfv : s₀.store.decodeE fv = some (.fvar d tyE)) (hN : Nest s₀.store [fv] d)
    (hwty : Expr.WScoped d tyE) (hwb : Expr.WScoped d bE) :
    Runs P env fe s₀ (inferLamsH k d fuel b 1 #[fv] [ty])
      (fun st res => ∃ v', st.decodeE res = some v' ∧ Expr.WScoped d v' ∧
        (do
          let bt ← (pureFns CheckMode.verified eager env).infer (d + 1) (bE.instantiate1 (.fvar d tyE))
          pure (Expr.forallE tyE (bt.abstract1 d))) = .ok v') := by
  have hwopen1 : Expr.WScoped (d + 1) (bE.instantiate1 (.fvar d tyE)) :=
    Expr.WScoped.instantiate1 hwty 0 hwb
  have hwopen : Expr.WScoped (d + 1) (bE.instantiateList [Expr.fvar d tyE].reverse) := by
    rw [List.reverse_singleton, instList_single]
    exact hwopen1
  refine (inferLamsH_loop henv hI hk fuel (n := 1) (fvs := #[fv]) (stk := [ty]) (FV := [Expr.fvar d tyE])
    (STK := [tyE]) hs hb (by simp [hfv]) (by simp [hty]) hwopen hwb (by simp [Expr.WScoped, hwty]) hN rfl ⟨hwty, trivial⟩).mono ?_
  rintro st res - ⟨v, hv, -, hp⟩
  rw [List.reverse_singleton] at hp
  have hchain := inferLams_sound fuel bE 1 [Expr.fvar d tyE] [tyE] v rfl hp
  rw [instList_single] at hchain
  have hX : (do
      let bt ← (pureFns CheckMode.verified eager env).infer (d + 1) (bE.instantiate1 (.fvar d tyE))
      pure (Expr.forallE tyE (bt.abstract1 d))) = .ok v := hchain
  refine ⟨v, hv, ?_, hX⟩
  obtain ⟨bt, hbt, hF⟩ := bind_okB hX
  have hwbt : Expr.WScoped (d + 1) bt := inferTypeCore_WScoped henv hbt hwopen1
  injection hF with hres
  subst hres
  simp only [Expr.WScoped]
  exact ⟨hwty, ConLeche.WScoped.abstract1 0 hwbt⟩

end ConLecheX86.Link
