module

public import ConLecheX86.M4a.ConstRes
public import ConLeche.Kernel.Checker

@[expose] public section

namespace ConLecheX86.Model

open ConLeche
open ConLecheX86.Link (noStrE)

/-- The two resolutions of a term agree. -/
def ResEq (env : Env) (e : Expr) : Prop := resolves env e = e.constsResolve env

theorem ResEq.of_resolves {env : Env} {e : Expr} (h : resolves env e = true) : ResEq env e := by
  unfold ResEq; rw [h, constsResolve_of_resolves h]

theorem ResEq.of_noStrE {env : Env} : ∀ {e : Expr}, noStrE e = true → ResEq env e := by
  intro e
  unfold ResEq
  induction e with
  | bvar | sort | const => intro _; rfl
  | lit l => cases l with
    | natVal n | byteArrayVal b => intro _; rfl
    | strVal s => intro h; cases h
  | fvar i ty ih => exact ih
  | app f a ihf iha =>
    simp only [noStrE, Bool.and_eq_true, resolves, Expr.constsResolve]
    exact fun h => by rw [ihf h.1, iha h.2]
  | lam ty b iht ihb | forallE ty b iht ihb =>
    simp only [noStrE, Bool.and_eq_true, resolves, Expr.constsResolve]
    exact fun h => by rw [iht h.1, ihb h.2]
  | letE ty v b iht ihv ihb =>
    simp only [noStrE, Bool.and_eq_true, resolves, Expr.constsResolve]
    exact fun h => by rw [iht h.1.1, ihv h.1.2, ihb h.2]
  | proj s i e ih =>
    simp only [noStrE, resolves, Expr.constsResolve]
    exact fun h => by rw [ih h]

/-- The value `v` in the place of the constant `n` along an application spine. -/
theorem ResEq.substConst0 {env : Env} {n : Name} {v : Expr} (hv : resolves env v = true) :
    ∀ {e : Expr}, noStrE e = true → ResEq env (Expr.substConst0 n v e) := by
  intro e
  induction e with
  | const c us =>
    intro h
    rw [Expr.substConst0]
    split
    · exact .of_resolves hv
    · exact .of_noStrE h
  | app f a ihf iha =>
    simp only [noStrE, Bool.and_eq_true, ResEq, Expr.substConst0, resolves, Expr.constsResolve]
    exact fun h => by rw [ihf h.1, iha h.2]
  | proj s i e ih =>
    simp only [noStrE, ResEq, Expr.substConst0, resolves, Expr.constsResolve]
    exact fun h => by rw [ih h]
  | bvar | sort | lit | fvar | lam | forallE | letE => exact .of_noStrE

/-- The value `v` in the place of the constant `n`, binders entered. -/
theorem ResEq.substConstAll {env : Env} {n : Name} {v : Expr} (hv : resolves env v = true) :
    ∀ {e : Expr}, noStrE e = true → ResEq env (Expr.substConstAll n v e) := by
  intro e
  induction e with
  | const c us =>
    intro h
    rw [Expr.substConstAll]
    split
    · exact .of_resolves hv
    · exact .of_noStrE h
  | app f a ihf iha =>
    simp only [noStrE, Bool.and_eq_true, ResEq, Expr.substConstAll, resolves, Expr.constsResolve]
    exact fun h => by rw [ihf h.1, iha h.2]
  | lam ty b iht ihb | forallE ty b iht ihb =>
    simp only [noStrE, Bool.and_eq_true, ResEq, Expr.substConstAll, resolves, Expr.constsResolve]
    exact fun h => by rw [iht h.1, ihb h.2]
  | letE ty v b iht ihv ihb =>
    simp only [noStrE, Bool.and_eq_true, ResEq, Expr.substConstAll, resolves, Expr.constsResolve]
    exact fun h => by rw [iht h.1.1, ihv h.1.2, ihb h.2]
  | proj s i e ih =>
    simp only [noStrE, ResEq, Expr.substConstAll, resolves, Expr.constsResolve]
    exact fun h => by rw [ih h]
  | bvar | sort | lit | fvar => exact .of_noStrE

/-! ## The pin variants -/

/-- Every term of a pin variant: the pins, the proofs, the type pins. -/
def pinTerms (ps : NatOpPinSet) : List Expr :=
  [ps.divPin, ps.modPin, ps.gcdPin, ps.landPin, ps.lorPin, ps.xorPin, ps.shiftLeftPin, ps.shiftRightPin,
    ps.stringPin, ps.ofListPin] ++
  (ps.divProofs ++ ps.modProofs ++ ps.gcdProofs ++ ps.landProofs ++ ps.lorProofs ++ ps.xorProofs ++
    ps.shiftLeftProofs ++ ps.shiftRightProofs ++ ps.stringProofs ++ ps.ofListProofs ++ ps.charOfNatProofs) ++
  (ps.divTypePins ++ ps.modTypePins ++ ps.gcdTypePins ++ ps.landTypePins ++ ps.lorTypePins ++ ps.xorTypePins ++
    ps.shiftLeftTypePins ++ ps.shiftRightTypePins ++ ps.stringTypePins ++ ps.ofListTypePins ++
    ps.charOfNatTypePins).map (·.2)

/-- No term of the variant has a string literal. -/
def PinNoStr (ps : NatOpPinSet) : Prop := ∀ e ∈ pinTerms ps, noStrE e = true

/-- **No term of a pin variant of the list has a string literal.** -/
def PinsNoStr (pins : List NatOpPinSet) : Prop := ∀ ps ∈ pins, PinNoStr ps

theorem PinNoStr.declPin {ps : NatOpPinSet} (h : PinNoStr ps) (c : Name) : noStrE (divModDeclPin ps c) = true := by
  apply h
  unfold divModDeclPin pinTerms
  repeat' split
  all_goals simp only [List.cons_append, List.mem_cons, true_or, or_true]

theorem PinNoStr.proofs {ps : NatOpPinSet} (h : PinNoStr ps) (c : Name) :
    ∀ p ∈ divModCertProofs ps c, noStrE p = true := by
  intro p hp
  apply h
  have key : p ∈ ps.divProofs ++ ps.modProofs ++ ps.gcdProofs ++ ps.landProofs ++ ps.lorProofs ++ ps.xorProofs ++
      ps.shiftLeftProofs ++ ps.shiftRightProofs ++ ps.stringProofs ++ ps.ofListProofs ++ ps.charOfNatProofs := by
    unfold divModCertProofs at hp
    repeat' split at hp
    all_goals simp only [List.mem_append, hp, true_or, or_true]
  unfold pinTerms
  exact List.mem_append_left _ (List.mem_append_right _ key)

theorem PinNoStr.typePins {ps : NatOpPinSet} (h : PinNoStr ps) (c : Name) :
    ∀ p ∈ divModTypePins ps c, noStrE p.2 = true := by
  intro p hp
  apply h
  have key : p ∈ ps.divTypePins ++ ps.modTypePins ++ ps.gcdTypePins ++ ps.landTypePins ++ ps.lorTypePins ++
      ps.xorTypePins ++ ps.shiftLeftTypePins ++ ps.shiftRightTypePins ++ ps.stringTypePins ++ ps.ofListTypePins ++
      ps.charOfNatTypePins := by
    unfold divModTypePins at hp
    repeat' split at hp
    all_goals simp only [List.mem_append, hp, true_or, or_true]
  unfold pinTerms
  exact List.mem_append_right _ (List.mem_map_of_mem key)

/-- The pinned statements of the `Nat` operations have no string literal. -/
theorem certStmts_noStrE {c : Name} (hc : c ∈ natDivModNames) :
    ∀ st ∈ divModCertStmts c, (∀ h ∈ st.1, noStrE h = true) ∧ noStrE st.2 = true := by
  simp only [natDivModNames, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end ConLecheX86.Model
