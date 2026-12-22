module

public import ConLecheX86.M2.ExtKeep
public import ConLeche.Kernel.Basis

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Link.Kept

/-! ## Terms without a string literal -/

/-- A term that holds no string literal. -/
def noStrE : Expr → Bool
  | .bvar _ | .sort _ | .const _ _ => true
  | .lit (.strVal _) => false
  | .lit _ => true
  | .fvar _ ty => noStrE ty
  | .app f a => noStrE f && noStrE a
  | .lam ty b | .forallE ty b => noStrE ty && noStrE b
  | .letE ty v b => noStrE ty && noStrE v && noStrE b
  | .proj _ _ e => noStrE e

/-- A term without a string literal resolves where con-leche's resolution holds. -/
theorem resolves_of_noStrE {env : Env} : ∀ {e : Expr}, noStrE e = true → e.constsResolve env = true →
    resolves env e = true := by
  intro e
  induction e with
  | bvar | sort => intro _ _; rfl
  | lit l =>
    cases l with
    | natVal n | byteArrayVal b => exact fun _ h => h
    | strVal s => exact fun h => nomatch h
  | const n us => exact fun _ h => h
  | fvar i ty ih => exact ih
  | app f a ihf iha =>
    simp only [noStrE, resolves, Expr.constsResolve, Bool.and_eq_true]
    exact fun hn h => ⟨ihf hn.1 h.1, iha hn.2 h.2⟩
  | lam ty b iht ihb | forallE ty b iht ihb =>
    simp only [noStrE, resolves, Expr.constsResolve, Bool.and_eq_true]
    exact fun hn h => ⟨iht hn.1 h.1, ihb hn.2 h.2⟩
  | letE ty v b iht ihv ihb =>
    simp only [noStrE, resolves, Expr.constsResolve, Bool.and_eq_true]
    exact fun hn h => ⟨⟨iht hn.1.1 h.1.1, ihv hn.1.2 h.1.2⟩, ihb hn.2 h.2⟩
  | proj s i e ih =>
    simp only [noStrE, resolves, Expr.constsResolve, Bool.and_eq_true]
    exact fun hn h => ⟨h.1, ih hn h.2⟩

/-- Other level parameters bring no string literal. -/
theorem noStrE_instantiateLevelParams (ps : List Name) (us : List Level) :
    ∀ e : Expr, noStrE (e.instantiateLevelParams ps us) = noStrE e := by
  intro e
  induction e with
  | bvar | sort | const | lit => rfl
  | fvar i ty ih => exact ih
  | app f a ihf iha => simp only [Expr.instantiateLevelParams, noStrE, ihf, iha]
  | lam ty b iht ihb | forallE ty b iht ihb => simp only [Expr.instantiateLevelParams, noStrE, iht, ihb]
  | letE ty v b iht ihv ihb => simp only [Expr.instantiateLevelParams, noStrE, iht, ihv, ihb]
  | proj s i e ih => simp only [Expr.instantiateLevelParams, noStrE, ih]

/-- A rule's right-hand side and the parameters it fires at hold no string literal. -/
def noStrR (r : RecRule) : Bool :=
  noStrE r.rhs && match r.fire with
    | .nested _ ps => ps.all noStrE
    | _ => true

/-- A constant whose stored terms hold no string literal. -/
def noStrC (c : ConstantInfo) : Bool :=
  noStrE c.toConstantVal.type && match c with
    | .defnInfo _ v _ => noStrE v
    | .recInfo _ _ _ _ rules => rules.all noStrR
    | _ => true

theorem noStrC_atLps (c : ConstantInfo) (ps : List Name) (h : noStrC c = true) : noStrC (c.atLps ps) = true := by
  cases c <;>
    simp only [noStrC, ConstantInfo.atLps, ConstantVal.atLps, ConstantInfo.toConstantVal,
      noStrE_instantiateLevelParams, Bool.and_eq_true, Bool.and_true, List.all_map] at h ⊢ <;>
    first | exact h | skip
  refine ⟨h.1, ?_⟩
  rw [List.all_eq_true] at h ⊢
  intro r hr
  have := h.2 r hr
  simp only [noStrR, Function.comp_apply, noStrE_instantiateLevelParams, Bool.and_eq_true] at this ⊢
  refine ⟨this.1, ?_⟩
  cases hf : r.fire <;> simp only [hf, RecRuleFire.atLps] at this ⊢
  exact this.2

/-! ## The stored constants -/

/-- **A constant without a string literal, stored in a well-formed environment, resolves with `Char.ofNat` asked at
one.** -/
theorem constResT_of_noStr {env : Env} (h : EnvWF env) {c : ConstantInfo} (hc : c ∈ env.consts)
    (hn : noStrC c = true) : ConstResT env c := by
  obtain ⟨-, -, h3, -, h5, h6⟩ := h.consts c hc
  simp only [noStrC, Bool.and_eq_true] at hn
  refine ⟨resolves_of_noStrE hn.1 h3, fun cv v hh he => ?_, fun cv mI rP isK rules he r hr => ?_⟩
  · subst he
    exact resolves_of_noStrE hn.2 (h5 cv v hh rfl).2.2.1
  · subst he
    have hr' : noStrR r = true := List.all_eq_true.mp hn.2 r hr
    simp only [noStrR, Bool.and_eq_true] at hr'
    obtain ⟨-, -, g3, -, g5⟩ := h6 cv mI rP isK rules rfl r hr
    refine ⟨resolves_of_noStrE hr'.1 g3, fun lvls pins hfi p hp => ?_⟩
    have hp' := hr'.2
    rw [hfi] at hp'
    exact resolves_of_noStrE (List.all_eq_true.mp hp' p hp) ((g5 lvls pins hfi).2.2.1 p hp).2.2.1

/-- The pinned quotient package holds no string literal. -/
theorem noStrC_quotPinOf (b : Bool) (k : QuotKind) : noStrC (quotPinOf b k) = true := by
  cases b <;> cases k <;> decide

/-- **What a quotient record stores resolves** in the well-formed environment that stores it. -/
theorem constResT_quotAt {env : Env} (h : EnvWF env) {k : QuotKind} {cv : ConstantVal}
    (hc : quotAt k cv ∈ env.consts) : ConstResT env (quotAt k cv) :=
  constResT_of_noStr h hc (noStrC_atLps _ _ (noStrC_quotPinOf _ _))

/-- **A constant that is no recursor resolves where it is stored**, if its type and a definition's value resolved
before it was. -/
theorem constResT_plain {env env' : Env} {c : ConstantInfo}
    (hf : ∀ n, (env.find? n).isSome = true → (env'.find? n).isSome = true)
    (ht : resolves env c.toConstantVal.type = true)
    (hv : ∀ cv v h, c = .defnInfo cv v h → resolves env v = true)
    (hr : ∀ cv mI rP isK rules, c ≠ .recInfo cv mI rP isK rules) : ConstResT env' c :=
  ⟨resolves_mono hf ht, fun cv v h he => resolves_mono hf (hv cv v h he),
    fun cv mI rP isK rules he => absurd he (hr cv mI rP isK rules)⟩

end ConLecheX86.Link
