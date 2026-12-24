module

public import ConLecheX86.M3k.Memo
public import ConLecheX86.M3k.Triple
public import ConLecheX86.M3k.Fresh
public import ConLecheX86.M3k.EnvGrow

public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model Std.WP
open scoped Lean.Order

variable {P env : Env} {fe : EnvV}

/-! ## T10's view law -/

/-- **A read of T10 after `putRule`** is the put entry or an old entry (the cell written drops its old
key: that key then reads none, which only makes a read fail). -/
theorem RState.ruleBody_putRule {s : RState} {k k' : Handle × Handle × Handle} {v v' : Handle}
    (h : (s.putRule k v).ruleBody.get? k' = some v') :
    (k = k' ∧ v = v') ∨ s.ruleBody.get? k' = some v' := by
  simp only [RState.ruleBody, RState.putRule] at h ⊢
  generalize ruleSlot s.sideLog k = i at h
  generalize ruleSlot s.sideLog k' = j at h ⊢
  rw [Std.HashMap.getElem?_insert] at h
  by_cases hc : (i == j) = true
  · rw [ite_eq_left hc] at h
    dsimp only at h
    by_cases hk : (k == k') = true
    · rw [ite_eq_left hk] at h
      cases h
      exact Or.inl ⟨eq_of_beq hk, rfl⟩
    · rw [ite_eq_right hk] at h
      cases h
  · rw [ite_eq_right hc] at h
    exact Or.inr h

/-! ## Run equations -/

theorem ruleBodyAtH_run (compute : Handle × Handle × Handle → RM Handle) (k : Handle × Handle × Handle)
    (s₀ : RState) :
    ruleBodyAtH fe compute k s₀ =
      match s₀.ruleBody.get? k with
      | some i => .ok (i, s₀)
      | none =>
        match compute k s₀ with
        | .ok (i, s₁) =>
          .ok (i, if fe.base.declared s₁.store k.1 = true then s₁.putRule k i else s₁)
        | .error e => .error e := by
  simp only [ruleBodyAtH, probeRuleBody, putRuleBody, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind, modify, modifyGet,
    MonadStateOf.modifyGet]
  cases hl : s₀.ruleBody.get? k with
  | some r => rfl
  | none =>
    show StateT.bind (compute k) _ s₀ = _
    simp only [StateT.bind, StateT.pure, bind, Except.bind, pure, Except.pure]
    cases compute k s₀ <;> rfl

/-- **The constant-type put with the refresh**: `kr_fresh` at the key (`RState.freshFor`; an
undecodable walk stops), then the R-bit policy at the refreshed state. -/
theorem putConstTyF_run (fe : EnvV) (k v : Handle) (s₀ : RState) :
    putConstTyF fe k v s₀ =
      match s₀.freshFor fe k with
      | some s₁ => .ok ((), if s₁.store.resBit k = true then
          { s₁ with constTy := s₁.constTy.put k v } else s₁)
      | none => .error .exhausted := by
  simp only [putConstTyF, freshH, putConstTy, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, set, MonadStateOf.set, throw, throwThe, MonadExceptOf.throw,
    pure, Except.pure, Except.bind, modify, modifyGet, MonadStateOf.modifyGet]
  cases s₀.freshFor fe k <;> rfl

/-- **The constant-value put with the refresh.** -/
theorem putConstValF_run (fe : EnvV) (k v : Handle) (s₀ : RState) :
    putConstValF fe k v s₀ =
      match s₀.freshFor fe k with
      | some s₁ => .ok ((), if s₁.store.resBit k = true then
          { s₁ with constVal := s₁.constVal.put k v } else s₁)
      | none => .error .exhausted := by
  simp only [putConstValF, freshH, putConstVal, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, set, MonadStateOf.set, throw, throwThe, MonadExceptOf.throw,
    pure, Except.pure, Except.bind, modify, modifyGet, MonadStateOf.modifyGet]
  cases s₀.freshFor fe k <;> rfl

theorem constTyAtFH_run (fe : EnvV) (compute : Handle → RM Handle) (k : Handle) (s₀ : RState) :
    constTyAtFH fe compute k s₀ =
      match (s₀.constTy.get? k).filter fun i => decide (1 < i) with
      | some i => .ok (i, s₀)
      | none =>
        match compute k s₀ with
        | .ok (i, s₁) =>
          match s₁.freshFor fe k with
          | some s₂ => .ok (i, if s₂.store.resBit k = true then
              { s₂ with constTy := s₂.constTy.put k i } else s₂)
          | none => .error .exhausted
        | .error e => .error e := by
  simp only [constTyAtFH, probeConstTyAt, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.pure, Except.bind]
  cases hl : (s₀.constTy.get? k).filter fun i => decide (1 < i) with
  | some r => rfl
  | none =>
    show StateT.bind (compute k) _ s₀ = _
    simp only [StateT.bind, StateT.pure, bind, Except.bind, pure, Except.pure]
    cases compute k s₀ with
    | error e => rfl
    | ok p =>
      obtain ⟨i, s₁⟩ := p
      dsimp only
      rw [putConstTyF_run]
      cases s₁.freshFor fe k <;> rfl

theorem constValAtFH_run (fe : EnvV) (compute : Handle → RM Handle) (k : Handle) (s₀ : RState) :
    constValAtFH fe compute k s₀ =
      match s₀.constVal.get? k with
      | some i => .ok (i, s₀)
      | none =>
        match compute k s₀ with
        | .ok (i, s₁) =>
          match s₁.freshFor fe k with
          | some s₂ => .ok (i, if s₂.store.resBit k = true then
              { s₂ with constVal := s₂.constVal.put k i } else s₂)
          | none => .error .exhausted
        | .error e => .error e := by
  simp only [constValAtFH, probeConstVal, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.pure, Except.bind]
  cases hl : s₀.constVal.get? k with
  | some r => rfl
  | none =>
    show StateT.bind (compute k) _ s₀ = _
    simp only [StateT.bind, StateT.pure, bind, Except.bind, pure, Except.pure]
    cases compute k s₀ with
    | error e => rfl
    | ok p =>
      obtain ⟨i, s₁⟩ := p
      dsimp only
      rw [putConstValF_run]
      cases s₁.freshFor fe k <;> rfl

/-! ## The puts keep the invariant -/

theorem KOK.putConstTy {s : RState} (h : KOK P env fe s) {k v : Handle} {n : Name}
    {us : List Level} {ci : ConstantInfo} (hk : s.store.decodeE k = some (.const n us))
    (hci : env.find? n = some ci)
    (hv : s.store.decodeE v = some (ci.toConstantVal.type.instantiateLevelParams
      ci.toConstantVal.levelParams us)) :
    KOK P env fe (if s.store.resBit k = true then { s with constTy := s.constTy.put k v } else s) := by
  split
  · rename_i hb
    exact { h with
      constTy := fun k' i' hki => by
        rcases Memo.get?_put hki with ⟨rfl, rfl⟩ | hold
        · exact .inr ⟨n, us, ci, hk, h.res_of_bit hb hk, hci, hv⟩
        · exact h.constTy k' i' hold }
  · exact h

/-- **The mark 'asked once' at a constant's node**: no type is kept by it. -/
theorem KOK.markConstTy {s : RState} (h : KOK P env fe s) (k : Handle) : KOK P env fe { s with constTy := s.constTy.put k 1 } :=
  { h with
    constTy := fun k' i' hki => by
      rcases Memo.get?_put hki with ⟨rfl, rfl⟩ | hold
      · exact .inl rfl
      · exact h.constTy k' i' hold }

theorem KOK.putConstVal {s : RState} (h : KOK P env fe s) {k v : Handle} {n : Name}
    {us : List Level} {cv : ConstantVal} {val : Expr} {hint : ReducibilityHint}
    (hk : s.store.decodeE k = some (.const n us))
    (hci : env.find? n = some (.defnInfo cv val hint))
    (hv : s.store.decodeE v = some (val.instantiateLevelParams cv.levelParams us))
    (hl : us.length = cv.levelParams.length) :
    KOK P env fe (if s.store.resBit k = true then { s with constVal := s.constVal.put k v } else s) := by
  split
  · rename_i hb
    exact { h with
      constVal := fun k' i' hki => by
        rcases Memo.get?_put hki with ⟨rfl, rfl⟩ | hold
        · exact ⟨n, us, cv, val, hint, hk, h.res_of_bit hb hk, hci, hv, hl⟩
        · exact h.constVal k' i' hold }
  · exact h

/-- **The constant-type put with its refresh keeps the invariant**; the store changes only in its R
bits (`KOK.freshFor`) and grows. -/
theorem KOK.putConstTyF {s s' : RState} (h : KOK P env fe s) {k v : Handle} {n : Name}
    {us : List Level} {ci : ConstantInfo} (hk : s.store.decodeE k = some (.const n us))
    (hci : env.find? n = some ci)
    (hv : s.store.decodeE v = some (ci.toConstantVal.type.instantiateLevelParams
      ci.toConstantVal.levelParams us))
    (hr : putConstTyF fe k v s = .ok ((), s')) :
    KOK P env fe s' ∧ s'.store = { s.store with res := s'.store.res } ∧ s.store.Ext s'.store := by
  rw [putConstTyF_run] at hr
  cases hf : s.freshFor fe k with
  | none => rw [hf] at hr; cases hr
  | some s₁ =>
    rw [hf] at hr
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hr
    subst hr
    obtain ⟨h₁, -, hst, hx, -⟩ := h.freshFor hk hf
    refine ⟨h₁.putConstTy (decodeE_ext hx hk) hci (decodeE_ext hx hv), ?_, ?_⟩
    · split <;> exact hst
    · split <;> exact hx

/-- **The constant-value put with its refresh keeps the invariant.** -/
theorem KOK.putConstValF {s s' : RState} (h : KOK P env fe s) {k v : Handle} {n : Name}
    {us : List Level} {cv : ConstantVal} {val : Expr} {hint : ReducibilityHint}
    (hk : s.store.decodeE k = some (.const n us))
    (hci : env.find? n = some (.defnInfo cv val hint))
    (hv : s.store.decodeE v = some (val.instantiateLevelParams cv.levelParams us))
    (hl : us.length = cv.levelParams.length)
    (hr : putConstValF fe k v s = .ok ((), s')) :
    KOK P env fe s' ∧ s'.store = { s.store with res := s'.store.res } ∧ s.store.Ext s'.store := by
  rw [putConstValF_run] at hr
  cases hf : s.freshFor fe k with
  | none => rw [hf] at hr; cases hr
  | some s₁ =>
    rw [hf] at hr
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hr
    subst hr
    obtain ⟨h₁, -, hst, hx, -⟩ := h.freshFor hk hf
    refine ⟨h₁.putConstVal (decodeE_ext hx hk) hci (decodeE_ext hx hv) hl, ?_, ?_⟩
    · split <;> exact hst
    · split <;> exact hx

/-- A name handle the table declares names a constant of the prefix environment. -/
theorem EnvOK.declared_find {st : Store} {E : EnvT} {P : Env} (h : EnvOK st E P) {c : Handle}
    {nc : Name} (hd : E.declared st c = true) (hc : st.decodeN c = some nc) :
    (P.find? nc).isSome = true := by
  unfold EnvT.declared at hd
  obtain ⟨cH, hcH⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨-, ci, hci⟩ := EnvOK.findH_dec h hcH
  have hf := h.find c nc hc
  rw [hcH, Option.bind_some, hci] at hf
  rw [← hf]; rfl

theorem KOK.putRuleBody {s : RState} (h : KOK P env fe s) {c j ls v : Handle} {nc nj : Name}
    {us : List Level} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    {rl : RecRule}
    (hc : s.store.decodeN c = some nc) (hj : s.store.decodeN j = some nj)
    (hls : s.store.decodeLs ls = some us)
    (hf : env.find? nc = some (.recInfo cv mI rP isK rules))
    (hrl : rules.find? (fun r' => r'.ctor == nj) = some rl)
    (hv : s.store.decodeE v = some ((rl.rhs.lamBody (rP + rl.nfields)).instantiateLevelParams
      cv.levelParams us)) :
    KOK P env fe (if fe.base.declared s.store c = true then s.putRule (c, j, ls) v else s) := by
  split
  · rename_i hd
    exact { h with
      ruleBody := fun c' j' ls' i' hki => by
        rcases RState.ruleBody_putRule hki with ⟨heq, rfl⟩ | hold
        · simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl, rfl⟩ := heq
          exact ⟨nc, nj, us, cv, mI, rP, isK, rules, rl, hc, hj, hls,
            EnvOK.declared_find h.base hd hc, hf, hrl, hv⟩
        · exact h.ruleBody c' j' ls' i' hold }
  · exact h

theorem KOKL.putConstTy {s : RState} (h : KOKL P env fe s) {k v : Handle} {n : Name}
    {us : List Level} {ci : ConstantInfo} (hk : s.store.decodeE k = some (.const n us))
    (hci : env.find? n = some ci)
    (hv : s.store.decodeE v = some (ci.toConstantVal.type.instantiateLevelParams
      ci.toConstantVal.levelParams us)) :
    KOKL P env fe (if s.store.resBit k = true then { s with constTy := s.constTy.put k v } else s) :=
  h.frame (h.toKOK.putConstTy hk hci hv) (by split <;> rfl) (by split <;> rfl)
    (by split <;> exact Store.Ext.refl _) (by split <;> rfl)

theorem KOKL.putConstVal {s : RState} (h : KOKL P env fe s) {k v : Handle} {n : Name}
    {us : List Level} {cv : ConstantVal} {val : Expr} {hint : ReducibilityHint}
    (hk : s.store.decodeE k = some (.const n us))
    (hci : env.find? n = some (.defnInfo cv val hint))
    (hv : s.store.decodeE v = some (val.instantiateLevelParams cv.levelParams us))
    (hl : us.length = cv.levelParams.length) :
    KOKL P env fe (if s.store.resBit k = true then { s with constVal := s.constVal.put k v } else s) :=
  h.frame (h.toKOK.putConstVal hk hci hv hl) (by split <;> rfl) (by split <;> rfl)
    (by split <;> exact Store.Ext.refl _) (by split <;> rfl)

theorem KOKL.putRuleBody {s : RState} (h : KOKL P env fe s) {c j ls v : Handle} {nc nj : Name}
    {us : List Level} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    {rl : RecRule}
    (hc : s.store.decodeN c = some nc) (hj : s.store.decodeN j = some nj)
    (hls : s.store.decodeLs ls = some us)
    (hf : env.find? nc = some (.recInfo cv mI rP isK rules))
    (hrl : rules.find? (fun r' => r'.ctor == nj) = some rl)
    (hv : s.store.decodeE v = some ((rl.rhs.lamBody (rP + rl.nfields)).instantiateLevelParams
      cv.levelParams us)) :
    KOKL P env fe (if fe.base.declared s.store c = true then s.putRule (c, j, ls) v else s) :=
  h.frame (h.toKOK.putRuleBody hc hj hls hf hrl hv) (by split <;> rfl) (by split <;> rfl)
    (by split <;> exact Store.Ext.refl _) (by split <;> rfl)

/-! ## What `compute` meets, and the cache wrappers meet the same -/

/-- **The constant-type cache's contract** (con-leche `constTyAtM`): at a const node `k` decoding to
`.const n us`, an accepted run keeps `KOKL`, grows the store, and returns the constant's type at `us`. -/
@[expose] def ConstTySpec (P env : Env) (fe : EnvV) (compute : Handle → RM Handle) : Prop :=
  ∀ (s₀ : RState) (k : Handle) (n : Name) (us : List Level),
    KOKL P env fe s₀ → s₀.store.decodeE k = some (.const n us) →
    ⦃fun s => s = s₀⦄ compute k
    ⦃fun r s' => KOKL P env fe s' ∧ s₀.store.Ext s'.store ∧ ∃ ci, env.find? n = some ci ∧
      s'.store.decodeE r = some (ci.toConstantVal.type.instantiateLevelParams
        ci.toConstantVal.levelParams us); ⊤⦄

/-- **The definition-value cache's contract** (con-leche `constValAtM`). -/
@[expose] def ConstValSpec (P env : Env) (fe : EnvV) (compute : Handle → RM Handle) : Prop :=
  ∀ (s₀ : RState) (k : Handle) (n : Name) (us : List Level),
    KOKL P env fe s₀ → s₀.store.decodeE k = some (.const n us) →
    ⦃fun s => s = s₀⦄ compute k
    ⦃fun r s' => KOKL P env fe s' ∧ s₀.store.Ext s'.store ∧ ∃ cv val hint,
      env.find? n = some (.defnInfo cv val hint) ∧
      s'.store.decodeE r = some (val.instantiateLevelParams cv.levelParams us); ⊤⦄

/-- **The rule-body cache's contract** (con-leche `ruleBodyAtM`): recursor name `c`, constructor name `j`,
level list `ls`. -/
@[expose] def RuleBodySpec (P env : Env) (fe : EnvV)
    (compute : Handle × Handle × Handle → RM Handle) : Prop :=
  ∀ (s₀ : RState) (c j ls : Handle) (nc nj : Name) (us : List Level),
    KOKL P env fe s₀ → s₀.store.decodeN c = some nc → s₀.store.decodeN j = some nj →
    s₀.store.decodeLs ls = some us →
    ⦃fun s => s = s₀⦄ compute (c, j, ls)
    ⦃fun r s' => KOKL P env fe s' ∧ s₀.store.Ext s'.store ∧ ∃ cv mI rP isK rules rl,
      env.find? nc = some (.recInfo cv mI rP isK rules) ∧
      rules.find? (fun r' => r'.ctor == nj) = some rl ∧
      s'.store.decodeE r = some ((rl.rhs.lamBody (rP + rl.nfields)).instantiateLevelParams
        cv.levelParams us); ⊤⦄

/-- **The constant-type cache with the refresh at its put meets the same contract.** -/
theorem constTyAtFH_step {compute : Handle → RM Handle} (hc : ConstTySpec P env fe compute) :
    ConstTySpec P env fe (constTyAtFH fe compute) := by
  intro s₀ k n us hs hk
  refine triple_iff_run.mpr fun r s' hr => ?_
  rw [constTyAtFH_run] at hr
  cases hl : (s₀.constTy.get? k).filter fun i => decide (1 < i) with
  | some r₀ =>
    simp only [hl, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨hl, h1⟩ := Option.filter_eq_some_iff.mp hl
    rcases hs.constTy k r₀ hl with rfl | ⟨n', us', ci, hk', -, hf, hi⟩
    · simp at h1
    rw [hk] at hk'
    simp only [Option.some.injEq, Expr.const.injEq] at hk'
    obtain ⟨rfl, rfl⟩ := hk'
    exact ⟨hs, Store.Ext.refl _, ci, hf, hi⟩
  | none =>
    simp only [hl] at hr
    cases hb₁ : compute k s₀ with
    | error x => rw [hb₁] at hr; cases hr
    | ok p =>
      obtain ⟨r₁, s₁⟩ := p
      simp only [hb₁] at hr
      obtain ⟨hs₁, hx₁, ci, hf, hv⟩ := triple_iff_run.mp (hc s₀ k n us hs hk) r₁ s₁ hb₁
      have hk₁ := decodeE_ext hx₁ hk
      cases hfr : s₁.freshFor fe k with
      | none => rw [hfr] at hr; cases hr
      | some s₂ =>
        rw [hfr] at hr
        simp only [Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨hs₂, -, -, hx₂, -⟩ := hs₁.freshFor hk₁ hfr
        refine ⟨hs₂.putConstTy (decodeE_ext hx₂ hk₁) hf (decodeE_ext hx₂ hv), ?_, ci, hf, ?_⟩
        · split <;> exact hx₁.trans hx₂
        · split <;> exact decodeE_ext hx₂ hv

/-- **The definition-value cache with the refresh at its put meets the same contract** at a key with its definition's
number of levels: the invariant keeps that number with every value, and `compute` does not test it. -/
theorem constValAtFH_step {compute : Handle → RM Handle} (hc : ConstValSpec P env fe compute)
    (s₀ : RState) (k : Handle) (n : Name) (us : List Level) (hs : KOKL P env fe s₀)
    (hk : s₀.store.decodeE k = some (.const n us))
    (hlen : ∀ cv val hint, env.find? n = some (.defnInfo cv val hint) → us.length = cv.levelParams.length) :
    ⦃fun s => s = s₀⦄ constValAtFH fe compute k
    ⦃fun r s' => KOKL P env fe s' ∧ s₀.store.Ext s'.store ∧ ∃ cv val hint,
      env.find? n = some (.defnInfo cv val hint) ∧
      s'.store.decodeE r = some (val.instantiateLevelParams cv.levelParams us); ⊤⦄ := by
  refine triple_iff_run.mpr fun r s' hr => ?_
  rw [constValAtFH_run] at hr
  cases hl : s₀.constVal.get? k with
  | some r₀ =>
    simp only [hl, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨n', us', cv, val, hint, hk', -, hf, hi, -⟩ := hs.constVal k r₀ hl
    rw [hk] at hk'
    simp only [Option.some.injEq, Expr.const.injEq] at hk'
    obtain ⟨rfl, rfl⟩ := hk'
    exact ⟨hs, Store.Ext.refl _, cv, val, hint, hf, hi⟩
  | none =>
    simp only [hl] at hr
    cases hb₁ : compute k s₀ with
    | error x => rw [hb₁] at hr; cases hr
    | ok p =>
      obtain ⟨r₁, s₁⟩ := p
      simp only [hb₁] at hr
      obtain ⟨hs₁, hx₁, cv, val, hint, hf, hv⟩ := triple_iff_run.mp (hc s₀ k n us hs hk) r₁ s₁ hb₁
      have hk₁ := decodeE_ext hx₁ hk
      cases hfr : s₁.freshFor fe k with
      | none => rw [hfr] at hr; cases hr
      | some s₂ =>
        rw [hfr] at hr
        simp only [Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨hs₂, -, -, hx₂, -⟩ := hs₁.freshFor hk₁ hfr
        refine ⟨hs₂.putConstVal (decodeE_ext hx₂ hk₁) hf (decodeE_ext hx₂ hv) (hlen cv val hint hf), ?_, cv, val,
          hint, hf, ?_⟩
        · split <;> exact hx₁.trans hx₂
        · split <;> exact decodeE_ext hx₂ hv

theorem ruleBodyAtH_step {compute : Handle × Handle × Handle → RM Handle}
    (hc : RuleBodySpec P env fe compute) : RuleBodySpec P env fe (ruleBodyAtH fe compute) := by
  intro s₀ c j ls nc nj us hs hcn hjn hls
  refine triple_iff_run.mpr fun r s' hr => ?_
  rw [ruleBodyAtH_run] at hr
  cases hl : s₀.ruleBody.get? (c, j, ls) with
  | some r₀ =>
    simp only [hl, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨nc', nj', us', cv, mI, rP, isK, rules, rl, hc', hj', hls', -, hf, hrl, hi⟩ :=
      hs.ruleBody c j ls r₀ hl
    rw [hcn] at hc'; rw [hjn] at hj'; rw [hls] at hls'
    cases hc'; cases hj'; cases hls'
    exact ⟨hs, Store.Ext.refl _, cv, mI, rP, isK, rules, rl, hf, hrl, hi⟩
  | none =>
    simp only [hl] at hr
    cases hb₁ : compute (c, j, ls) s₀ with
    | error x => rw [hb₁] at hr; cases hr
    | ok p =>
      obtain ⟨r₁, s₁⟩ := p
      simp only [hb₁, Except.ok.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨hs₁, hx₁, cv, mI, rP, isK, rules, rl, hf, hrl, hv⟩ :=
        triple_iff_run.mp (hc s₀ c j ls nc nj us hs hcn hjn hls) r₁ s₁ hb₁
      refine ⟨hs₁.putRuleBody (decodeN_ext hx₁ hcn) (decodeN_ext hx₁ hjn) (decodeLs_ext hx₁ hls)
        hf hrl hv, ?_, cv, mI, rP, isK, rules, rl, hf, hrl, ?_⟩
      · split <;> exact hx₁
      · split <;> exact hv

/-! ## whnfCore's memo (the loop is M3a's) -/

theorem whnfCoreLookupH_run (fe : EnvV) (eager cheap : Bool) (e : Handle) (s₀ : RState) :
    whnfCoreLookupH fe eager cheap e s₀ =
      .ok (if cheap then none
        else match ((s₀.memos eager).get .whnfCore).get? e with
          | some r => some r
          | none => if !fe.ovl.isEmpty then s₀.getL ((Slot.whnfCore).sid eager) e else none, s₀) := by
  cases cheap
  ·
    show probeU fe eager .whnfCore e s₀ =
      .ok (match ((s₀.memos eager).get .whnfCore).get? e with
        | some r => some r
        | none => if !fe.ovl.isEmpty then s₀.getL ((Slot.whnfCore).sid eager) e else none, s₀)
    cases hq : ((s₀.memos eager).get .whnfCore).get? e with
    | some r =>
      simp only [probeU, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
        Except.pure, Except.bind, hq]
    | none =>
      simp only [probeU, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
        Except.pure, Except.bind, hq]
      split <;> rfl
  · rfl

/-- **A whnfCore memo hit is con-leche's answer** at the call's depth (the full mode). -/
theorem KOK.whnfCore_hit (henv : EnvWF env) {s : RState} (h : KOK P env fe s) {eager : Bool}
    {i r : Handle} {d : Nat} {e : Expr} (hget : ((s.memos eager).get .whnfCore).get? i = some r)
    (hi : s.store.decodeE i = some e) (hw : Expr.WScoped d e) :
    SimE (fun d e => whnfCore .verified eager env d e) d e s.store r := by
  obtain ⟨a, b, ha, hb, -, hop⟩ := (h.memos eager).slotAt .whnfCore i r hget
  rw [hi] at ha; cases ha
  have hrun := hop d hw.to_wscopedB
  exact ⟨b, hb, Slot.ws henv .whnfCore hrun hw, hrun⟩

end ConLecheX86.Link

/-! ## The initial state -/

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

variable {P env : Env} {fe : EnvV}

/-- The empty tables answer nothing (the unary probes). -/
theorem RState.getU_emptyTables {st : Store} {mn nS nX nP nL : Nat} {hm : HmSt} (e : Bool) (sl : Slot) (k : Handle) :
    RState.getU { store := st, maxNatSize := mn, sideLog := nS, xLog := nX, pairLog := nP, localLog := nL, hm := hm } e sl k
      = none := by
  cases e <;> cases sl <;> simp [RState.getU, Memo.get?_empty]

/-- An empty PAIR answers nothing (any state). -/
theorem RState.getB_of_pair_empty (s : RState) (e : Bool) (k : Handle × Handle) (h : s.pair = ∅) :
    s.getB e k = none := by
  unfold RState.getB; rw [h, Std.HashMap.getElem?_empty]

theorem RState.getB_emptyTables {st : Store} {mn nS nX nP nL : Nat} {hm : HmSt} (e : Bool) (k : Handle × Handle) :
    RState.getB { store := st, maxNatSize := mn, sideLog := nS, xLog := nX, pairLog := nP, localLog := nL, hm := hm } e k
      = none :=
  RState.getB_of_pair_empty _ e k rfl

/-- An empty T10 cell answers nothing, at any cell index (the view's match, by itself). -/
theorem RState.ruleCell_empty (m : Std.HashMap Nat ((Handle × Handle × Handle) × Handle))
    (k : Handle × Handle × Handle) (i : Nat) (h : m = ∅) :
    (match m[i]? with | some (k', b) => if k' == k then some b else none | none => none) = none := by
  rw [h, Std.HashMap.getElem?_empty]

/-- An empty T10 answers nothing (any state). In term form over `ruleCell_empty`: the kernel's replay
refuses the tactic proofs (simp under the view's binder) with "deep recursion" (region-225106). -/
theorem RState.ruleBody_of_ruleC_empty (s : RState) (k : Handle × Handle × Handle) (h : s.ruleC = ∅) :
    s.ruleBody.get? k = none :=
  RState.ruleCell_empty s.ruleC k (ruleSlot s.sideLog k) h

/-- The empty T10 answers nothing (through the general form, as `getB_emptyTables`). -/
theorem RState.ruleBody_emptyTables {st : Store} {mn nS nX nP nL : Nat} {hm : HmSt} (k : Handle × Handle × Handle) :
    (RState.ruleBody { store := st, maxNatSize := mn, sideLog := nS, xLog := nX, pairLog := nP, localLog := nL, hm := hm }).get? k
      = none :=
  RState.ruleBody_of_ruleC_empty _ k rfl

/-- An empty T12 cell answers nothing, at any cell index. -/
theorem RState.leqvCell_empty (m : Std.HashMap Nat ((Handle × Handle) × Bool)) (k : Handle × Handle)
    (i : Nat) (h : m = ∅) :
    (match m[i]? with | some (k', b) => if k' == k then some b else none | none => none) = none := by
  rw [h, Std.HashMap.getElem?_empty]

/-- An empty T12 answers nothing (any state), in term form as `ruleBody_of_ruleC_empty`. -/
theorem RState.eqv_of_leqvC_empty (s : RState) (k : Handle × Handle) (h : s.leqvC = ∅) :
    s.eqv.get? k = none :=
  RState.leqvCell_empty s.leqvC k (leqvSlot s.sideLog k) h

/-- The empty T12 answers nothing (through the general form, as `getB_emptyTables`). -/
theorem RState.eqv_emptyTables {st : Store} {mn nS nX nP nL : Nat} {hm : HmSt} (k : Handle × Handle) :
    (RState.eqv { store := st, maxNatSize := mn, sideLog := nS, xLog := nX, pairLog := nP, localLog := nL, hm := hm }).get? k
      = none :=
  RState.eqv_of_leqvC_empty _ k rfl

/-- **The knot's invariant at the start** (every table empty, at any sizes): what the store and the
environment view must meet. Covers `{ store := st }` (the sizes' defaults) and `RState.init st inLen`
(`KOK.initLen`). -/
theorem KOK.init {st : Store} {mn nS nX nP nL : Nat} {hm : HmSt} (hctx : st.ctx = []) (hwf : st.WF) (hbase : EnvOK st fe.base P)
    (hview : EnvOKV st fe env) (hres : st.ResOK P) (hT : HeadEnv P) (hT' : ViewEnv P env) (hz : ∀ x ∈ hm.mask, x = 0#64) (hE : Kept.EnvExtT P env)
    (ha : hm.ask = {} := by rfl) (hk : hm.rk = {} := by rfl) :
    KOK P env fe { store := st, maxNatSize := mn, sideLog := nS, xLog := nX, pairLog := nP, localLog := nL, hm := hm } where
  tabP := hT
  tabC := hT'
  maskOK := fun x hm _ => .inl (hz x hm)
  askOK := fun i a h => by rw [ha] at h; simp at h
  rkOK := fun i a h => by rw [hk] at h; simp at h
  ext := hE
  wf := hwf
  base := hbase
  view := hview
  res := hres
  plain := ⟨fun sl k v h => by
      cases sl <;> simp [RState.plain, RState.memos, MemoSet.get, RState.getU_emptyTables] at h,
    fun a b r h => by simp [RState.plain, RState.memos, RState.getB_emptyTables] at h,
    fun _ k v h => by simp [RState.plain, RState.memos, MemoSet.get, RState.getU_emptyTables] at h,
    fun k W h => by simp [RState.plain, RState.memos, RState.getW] at h,
    fun i a b r h => by simp [RState.plain, RState.memos, RState.wayAt] at h,
    fun a b r h => by simp [RState.plain, RState.memos] at h⟩
  eagerM := ⟨fun sl k v h => by
      cases sl <;> simp [RState.eagerM, RState.memos, MemoSet.get, RState.getU_emptyTables] at h,
    fun a b r h => by simp [RState.eagerM, RState.memos, RState.getB_emptyTables] at h, fun h => (nomatch h),
    fun k W h => by simp [RState.eagerM, RState.memos] at h,
    fun i a b r h => by simp [RState.eagerM, RState.memos, RState.wayAt] at h,
    fun a b r h => by simp [RState.eagerM, RState.memos] at h⟩
  constTy := fun k i h => by simp [Memo.get?_empty] at h
  constVal := fun k i h => by simp [Memo.get?_empty] at h
  ruleBody := fun c j ls i h => by rw [RState.ruleBody_emptyTables] at h; cases h
  lsimp := fun u v h => by simp [Memo.get?_empty] at h
  lnz := fun u b h => by simp [Memo.get?_empty] at h
  eqv := fun u v b h => by rw [RState.eqv_emptyTables] at h; cases h
  inst := fun k vs d r h => by simp [Memo.get?_empty] at h
  opened := ⟨by simp, fun p v h => by simp at h⟩
  names := ⟨fun p v h => by rw [hctx] at h; simp at h, by rw [hctx]; simp⟩
  strict := rfl

/-- **The knot's invariant at the checker's entry state** `RState.init st inLen` (the sizes from the
input length), with the openings' question on. -/
theorem KOK.initLen {st : Store} {inLen : Nat} (hctx : st.ctx = []) (hwf : st.WF) (hbase : EnvOK st fe.base P)
    (hview : EnvOKV st fe env) (hres : st.ResOK P) (hT : HeadEnv P) (hT' : ViewEnv P env) (hE : Kept.EnvExtT P env) :
    KOK P env fe (RState.init st inLen).up :=
  KOK.init hctx hwf hbase hview hres hT hT' (fun _ h => List.eq_of_mem_replicate h) hE

/-- **`KOKL` at the entry state**: `KOK.init`, and `LOK` holds
vacuously, T15 (`loc`) being empty there. -/
theorem KOKL.init {st : Store} {mn nS nX nP nL : Nat} {hm : HmSt} (hctx : st.ctx = []) (hwf : st.WF) (hbase : EnvOK st fe.base P)
    (hview : EnvOKV st fe env) (hres : st.ResOK P) (hT : HeadEnv P) (hT' : ViewEnv P env) (hz : ∀ x ∈ hm.mask, x = 0#64) (hE : Kept.EnvExtT P env)
    (ha : hm.ask = {} := by rfl) (hk : hm.rk = {} := by rfl) :
    KOKL P env fe { store := st, maxNatSize := mn, sideLog := nS, xLog := nX, pairLog := nP, localLog := nL, hm := hm } where
  toKOK := KOK.init hctx hwf hbase hview hres hT hT' hz hE ha hk
  lok :=
    { view := hview
      way0 := fun i w h => by simp at h
      way1 := fun i w h => by simp at h
      stamps := fun i w h => by simp at h
      boundary := fun _ i w h => by simp at h
      pairs := fun i w h => by simp at h
      at2 := Nat.zero_le _
      pairs2 := fun _ a b eager r h => by simp at h }

/-- `KOKL.init` at `RState.init`, with the openings' question on. -/
theorem KOKL.initLen {st : Store} {inLen : Nat} (hctx : st.ctx = []) (hwf : st.WF) (hbase : EnvOK st fe.base P)
    (hview : EnvOKV st fe env) (hres : st.ResOK P) (hT : HeadEnv P) (hT' : ViewEnv P env) (hE : Kept.EnvExtT P env) :
    KOKL P env fe (RState.init st inLen).up :=
  KOKL.init hctx hwf hbase hview hres hT hT' (fun _ h => List.eq_of_mem_replicate h) hE

/-- **The invariant between two questions at `RState.init`**, at the flag the entry state has itself. -/
theorem KOKB.initLen {st : Store} {inLen : Nat} (hctx : st.ctx = []) (hwf : st.WF) (hbase : EnvOK st fe.base P)
    (hview : EnvOKV st fe env) (hres : st.ResOK P) (hT : HeadEnv P) (hT' : ViewEnv P env) (hE : Kept.EnvExtT P env) :
    KOKB (RState.init st inLen).strict P env fe (RState.init st inLen) :=
  ⟨rfl, hctx, KOKL.initLen hctx hwf hbase hview hres hT hT' hE⟩

end ConLecheX86.Link
