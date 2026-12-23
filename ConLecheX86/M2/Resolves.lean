-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLeche.Kernel.CoreDefs

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-- Whether the constants of a string literal are stored, `Char.ofNat` among them. -/
def strLitKept (env : Env) : Bool := strLitStored env && (env.find? charOfNatName).isSome

/-- `Expr.constsResolve` with `strLitKept` at a string literal. -/
def resolves (env : Env) : Expr → Bool
  | .bvar _ | .sort _ => true
  | .lit (.natVal _) => natLitStored env
  | .lit (.strVal _) => strLitKept env
  | .lit (.byteArrayVal _) => byteLitStored env
  | .const n _ => (env.find? n).isSome
  | .fvar _ ty => resolves env ty
  | .app f a => resolves env f && resolves env a
  | .lam ty b | .forallE ty b => resolves env ty && resolves env b
  | .letE ty v b => resolves env ty && resolves env v && resolves env b
  | .proj s _ e => (env.find? s).isSome && resolves env e

theorem strLitKept_stored {env : Env} (h : strLitKept env = true) : strLitStored env = true :=
  (Bool.and_eq_true_iff.mp h).1

theorem strLitKept_charOfNat {env : Env} (h : strLitKept env = true) :
    (env.find? charOfNatName).isSome = true :=
  (Bool.and_eq_true_iff.mp h).2

/-- A term's constants are stored, `Char.ofNat` among a string literal's. -/
abbrev ResT (env : Env) (e : Expr) : Prop := resolves env e = true

/-- A resolved term's constants are stored. -/
theorem constsResolve_of_resolves {env : Env} : ∀ {e : Expr}, resolves env e = true →
    e.constsResolve env = true := by
  intro e
  induction e with
  | bvar | sort => intro _; rfl
  | lit l =>
    cases l with
    | natVal n => exact id
    | strVal s => exact strLitKept_stored
    | byteArrayVal b => exact id
  | const n us => exact id
  | fvar i ty ih => exact ih
  | app f a ihf iha =>
    simp only [resolves, Expr.constsResolve, Bool.and_eq_true]
    exact fun h => ⟨ihf h.1, iha h.2⟩
  | lam ty b iht ihb | forallE ty b iht ihb =>
    simp only [resolves, Expr.constsResolve, Bool.and_eq_true]
    exact fun h => ⟨iht h.1, ihb h.2⟩
  | letE ty v b iht ihv ihb =>
    simp only [resolves, Expr.constsResolve, Bool.and_eq_true]
    exact fun h => ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj s i e ih =>
    simp only [resolves, Expr.constsResolve, Bool.and_eq_true]
    exact fun h => ⟨h.1, ih h.2⟩

/-- Once `Char.ofNat` is stored, resolution is con-leche's. -/
theorem resolves_eq {env : Env} (hc : (env.find? charOfNatName).isSome = true) :
    ∀ e : Expr, resolves env e = e.constsResolve env := by
  intro e
  induction e with
  | bvar | sort | const => rfl
  | lit l =>
    cases l with
    | natVal n | byteArrayVal b => rfl
    | strVal s => simp only [resolves, strLitKept, hc, Bool.and_true, Expr.constsResolve]
  | fvar i ty ih => exact ih
  | app f a ihf iha => simp only [resolves, Expr.constsResolve, ihf, iha]
  | lam ty b iht ihb | forallE ty b iht ihb => simp only [resolves, Expr.constsResolve, iht, ihb]
  | letE ty v b iht ihv ihb => simp only [resolves, Expr.constsResolve, iht, ihv, ihb]
  | proj s i e ih => simp only [resolves, Expr.constsResolve, ih]

/-- Where no string literal resolves in con-leche's sense, resolution is con-leche's as well. -/
theorem resolves_of_constsResolve {env : Env}
    (hc : (env.find? charOfNatName).isSome = true ∨ strLitStored env = false) :
    ∀ {e : Expr}, e.constsResolve env = true → resolves env e = true := by
  rcases hc with hc | hs
  · intro e h
    rw [resolves_eq hc]; exact h
  · intro e
    induction e with
    | bvar | sort => intro _; rfl
    | lit l =>
      cases l with
      | natVal n | byteArrayVal b => exact id
      | strVal s =>
        intro h
        simp only [Expr.constsResolve, hs, Bool.false_eq_true] at h
    | const n us => exact id
    | fvar i ty ih => exact ih
    | app f a ihf iha =>
      simp only [resolves, Expr.constsResolve, Bool.and_eq_true]
      exact fun h => ⟨ihf h.1, iha h.2⟩
    | lam ty b iht ihb | forallE ty b iht ihb =>
      simp only [resolves, Expr.constsResolve, Bool.and_eq_true]
      exact fun h => ⟨iht h.1, ihb h.2⟩
    | letE ty v b iht ihv ihb =>
      simp only [resolves, Expr.constsResolve, Bool.and_eq_true]
      exact fun h => ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
    | proj s i e ih =>
      simp only [resolves, Expr.constsResolve, Bool.and_eq_true]
      exact fun h => ⟨h.1, ih h.2⟩

/-- Resolution only grows with the stored names. -/
theorem resolves_mono {env env' : Env}
    (hf : ∀ n, (env.find? n).isSome = true → (env'.find? n).isSome = true) :
    ∀ {e : Expr}, resolves env e = true → resolves env' e = true := by
  intro e
  induction e with
  | bvar | sort => intro _; rfl
  | lit l =>
    cases l with
    | natVal n =>
      simp only [resolves, natLitStored, Bool.and_eq_true]
      exact fun h => ⟨⟨hf _ h.1.1, hf _ h.1.2⟩, hf _ h.2⟩
    | strVal s =>
      intro h
      exact Bool.and_eq_true_iff.mpr ⟨strLitStored_of_find hf (strLitKept_stored h), hf _ (strLitKept_charOfNat h)⟩
    | byteArrayVal b => exact byteLitStored_of_find hf
  | const n us => exact hf n
  | fvar i ty ih => exact ih
  | app f a ihf iha =>
    simp only [resolves, Bool.and_eq_true]
    exact fun h => ⟨ihf h.1, iha h.2⟩
  | lam ty b iht ihb | forallE ty b iht ihb =>
    simp only [resolves, Bool.and_eq_true]
    exact fun h => ⟨iht h.1, ihb h.2⟩
  | letE ty v b iht ihv ihb =>
    simp only [resolves, Bool.and_eq_true]
    exact fun h => ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj s i e ih =>
    simp only [resolves, Bool.and_eq_true]
    exact fun h => ⟨hf _ h.1, ih h.2⟩

end ConLecheX86.Model
