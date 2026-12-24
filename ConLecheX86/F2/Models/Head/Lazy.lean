module

public import ConLecheX86.F2.Models.Head.Ends

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche

variable {mode : CheckMode} {eager : Bool} {env : Env} {c : Bool} {d : Nat} {P : Expr → Prop}

/-- `W` is `whnfCore`'s answer behind `k` unfoldings of `X`, each at an answer for which `P` holds. -/
inductive CoreChain (mode : CheckMode) (eager : Bool) (env : Env) (c : Bool) (d : Nat) (P : Expr → Prop) : Nat → Expr → Expr → Prop
  | done {X W : Expr} : whnfCore mode eager env d X c = .ok W → CoreChain mode eager env c d P 0 X W
  | next {k : Nat} {X W X₂ W' : Expr} : whnfCore mode eager env d X c = .ok W → P W → unfoldDefinition env W = some X₂ →
      CoreChain mode eager env c d P k X₂ W' → CoreChain mode eager env c d P (k + 1) X W'

/-- A step of `whnfCore` in front of a chain. -/
theorem CoreChain.up {k : Nat} {X' X W : Expr} (hu : Up mode eager env c d X' X) (h : CoreChain mode eager env c d P k X' W) :
    CoreChain mode eager env c d P k X W := by
  cases h with
  | done h => exact .done ((hu _).mp h)
  | next h hP hd h' => exact .next ((hu _).mp h) hP hd h'

/-- **A run in front of a chain.** -/
theorem CoreChain.run {k : Nat} {s s' : TState} {W : Expr} (hr : CRun mode eager env c d s s') (h : CoreChain mode eager env c d P k s'.term W) :
    CoreChain mode eager env c d P k s.term W := h.up hr.up

/-- **The definition at the head in front of a chain**: its value goes on with the same arguments under any environment. -/
theorem CoreChain.unfold {k : Nat} {K : Name} {us : List Level} {V V' A : List Expr} {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint} {W : Expr}
    (hf : env.find? K = some (.defnInfo cv value hint)) (hl : us.length = cv.levelParams.length)
    (hv : Good d 0 (value.instantiateLevelParams cv.levelParams us)) (hP : P (Expr.mkAppN (.const K us) A))
    (h : CoreChain mode eager env c d P k (TState.term ⟨value.instantiateLevelParams cv.levelParams us, V', A⟩) W) :
    CoreChain mode eager env c d P (k + 1) (TState.term ⟨.const K us, V, A⟩) W := by
  have e : TState.term ⟨.const K us, V, A⟩ = Expr.mkAppN (.const K us) A := by simp only [TState.term, inst_const]
  rw [e]
  refine .next (whnfCore_const A fun _ _ _ _ _ h => by rw [hf] at h; cases h) hP (X₂ := Expr.mkAppN (value.instantiateLevelParams cv.levelParams us) A) ?_ ?_
  · have hfn : (Expr.mkAppN (.const K us) A).getAppFn = .const K us := by rw [Expr.getAppFn_mkAppN]; rfl
    have hargs : (Expr.mkAppN (.const K us) A).getAppArgs = A := by rw [Expr.getAppArgs_mkAppN]; simp [Expr.getAppArgs]
    unfold unfoldDefinition
    rw [hfn]
    simp only [hf, hl, ↓reduceIte, hargs]
  · simpa only [TState.term, hv.closed] using h

/-- Two chains, one behind the other's last unfolding. -/
theorem CoreChain.trans {k k' : Nat} {X W X₂ W' : Expr} (h : CoreChain mode eager env c d P k X W) (hP : P W) (hd : unfoldDefinition env W = some X₂)
    (h' : CoreChain mode eager env c d P k' X₂ W') : CoreChain mode eager env c d P (k' + 1 + k) X W' := by
  induction h with
  | done h => exact .next h hP hd h'
  | next h hP₁ hd₁ _ ih => exact .next h hP₁ hd₁ (ih hP hd)

/-- A chain whose condition says no at once is `whnfCore`'s answer. -/
theorem CoreChain.zero {X W : Expr} (h : CoreChain mode eager env c d P 0 X W) : whnfCore mode eager env d X c = .ok W := by
  cases h with
  | done h => exact h

end ConLecheX86.Link.Head
