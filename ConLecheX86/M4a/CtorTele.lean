-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLeche.Kernel.Install

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-- **One constructor's type, as its install left it.** -/
def CtorTeleAt (env : Env) (cv : ConstantVal) (n : Nat) (T : Name) : Prop :=
  natOpName T = false ∧ ∃ cvT caps bs body us, env.find? T = some (.indInfo cvT caps) ∧ cv.type.stripPis n = some (bs, body) ∧
    body.getAppFn = .const T us ∧ us.length = cvT.levelParams.length ∧
    (caps.neverZero = true → ∃ bs' s, cvT.type.stripPis body.getAppArgs.length = some (bs', .sort s))

/-- A name that is stored, but not as a family that is recorded as never a proposition: `Quot`, whose constructor is stored by its pin and not by a block. -/
def NotPlain (env : Env) (T : Name) : Prop := ∃ ci, env.find? T = some ci ∧ ∀ cv caps, ci = .indInfo cv caps → caps.neverZero = false

/-- **Every stored constructor's type is as its install left it.** -/
def CtorTele (env : Env) : Prop := ∀ c cv nP nF T, env.find? c = some (.ctorInfo cv nP nF T) → CtorTeleAt env cv (nP + nF) T ∨ NotPlain env T

/-- No stored constructor has the name as its family. -/
def FamilyFree (env : Env) (n : Name) : Prop := ∀ k cv nP nF, env.find? k ≠ some (.ctorInfo cv nP nF n)

theorem CtorTele.empty : CtorTele Env.empty := fun c cv nP nF T h => by simp [Env.find?, Env.empty] at h

/-- One constructor's fact in an environment that keeps every lookup. -/
theorem CtorTeleAt.mono {env env' : Env} {cv : ConstantVal} {n : Nat} {T : Name} (h : CtorTeleAt env cv n T)
    (hf : ∀ n ci, env.find? n = some ci → env'.find? n = some ci) : CtorTeleAt env' cv n T := by
  obtain ⟨h0, cvT, caps, bs, body, us, h1, h2⟩ := h
  exact ⟨h0, cvT, caps, bs, body, us, hf _ _ h1, h2⟩

/-- An environment that keeps every lookup, and whose other constructors have the fact, has it. -/
theorem CtorTele.grow {env env' : Env} (h : CtorTele env) (hf : ∀ n ci, env.find? n = some ci → env'.find? n = some ci)
    (hn : ∀ c cv nP nF T, env.find? c = none → env'.find? c = some (.ctorInfo cv nP nF T) → CtorTeleAt env' cv (nP + nF) T ∨ NotPlain env' T) :
    CtorTele env' := by
  intro c cv nP nF T hc
  cases ho : env.find? c with
  | none => exact hn c cv nP nF T ho hc
  | some ci =>
    have := hf _ _ ho
    rw [hc] at this
    cases this
    rcases h c cv nP nF T ho with h1 | ⟨ci, h1, h2⟩
    · exact .inl (h1.mono hf)
    · exact .inr ⟨ci, hf _ _ h1, h2⟩

/-- A name that is not stored is the family of no stored constructor. -/
theorem CtorTele.free {env : Env} (h : CtorTele env) {n : Name} (hn : env.find? n = none) : FamilyFree env n := by
  intro k cv nP nF hk
  rcases h k cv nP nF n hk with ⟨-, _, _, -, -, -, h1, -⟩ | ⟨_, h1, -⟩ <;> rw [hn] at h1 <;> exact nomatch h1

theorem find_cons {env : Env} {c : ConstantInfo} {ts : List ProjTable} (n : Name) :
    Env.find? ⟨c :: env.consts, ts⟩ n = if (c.name == n) = true then some c else env.find? n := by
  simp only [Env.find?, List.find?_cons]
  split <;> simp_all

/-- One constructor's fact behind one more constant, whose name is not its family's. -/
theorem CtorTeleAt.cons {env : Env} {cv : ConstantVal} {n : Nat} {T : Name} {c : ConstantInfo} {ts : List ProjTable} (h : CtorTeleAt env cv n T)
    (hc : c.name ≠ T) : CtorTeleAt ⟨c :: env.consts, ts⟩ cv n T := by
  obtain ⟨h0, cvT, caps, bs, body, us, h1, h2⟩ := h
  exact ⟨h0, cvT, caps, bs, body, us, by rw [find_cons, ite_eq_right (by simpa using hc)]; exact h1, h2⟩

/-- **One more constant**: its name is the family of no constructor stored before, and if it is a constructor, it has the fact. -/
theorem CtorTele.cons {env : Env} {c : ConstantInfo} {ts : List ProjTable} (h : CtorTele env) (hT : FamilyFree env c.name)
    (hc : ∀ cv nP nF T, c = .ctorInfo cv nP nF T → c.name ≠ T ∧ CtorTeleAt env cv (nP + nF) T) : CtorTele ⟨c :: env.consts, ts⟩ := by
  intro k cv nP nF T hk
  rw [find_cons] at hk
  split at hk
  · obtain ⟨h1, h2⟩ := hc cv nP nF T (Option.some.inj hk)
    exact .inl (h2.cons h1)
  · have hne : c.name ≠ T := fun he => hT k cv nP nF (he ▸ hk)
    rcases h k cv nP nF T hk with h1 | ⟨ci, h1, h2⟩
    · exact .inl (h1.cons hne)
    · exact .inr ⟨ci, by rw [find_cons, ite_eq_right (by simpa using hne)]; exact h1, h2⟩

/-- A constant that is no constructor of the name's leaves it no constructor's family. -/
theorem FamilyFree.cons {env : Env} {c : ConstantInfo} {ts : List ProjTable} {n : Name} (h : FamilyFree env n)
    (hc : ∀ cv nP nF, c ≠ .ctorInfo cv nP nF n) : FamilyFree ⟨c :: env.consts, ts⟩ n := by
  intro k cv nP nF hk
  rw [find_cons] at hk
  split at hk
  · exact hc cv nP nF (Option.some.inj hk)
  · exact h k cv nP nF hk

end ConLecheX86.Model
