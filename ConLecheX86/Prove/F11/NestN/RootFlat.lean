-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.M4b.Positivity

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.Prove.F11.NestN

variable {σ : Type} [IndCtx σ]

/-! ## Small monad facts in `AM σ` -/

omit [IndCtx σ] in
theorem map_ite' {α β : Type} (f : α → β) (c : Prop) [Decidable c] (a b : AM σ α) :
    f <$> (if c then a else b) = if c then f <$> a else f <$> b := by
  split <;> rfl

omit [IndCtx σ] in
theorem map_dite' {α β : Type} (f : α → β) (c : Prop) [Decidable c] (a : c → AM σ α)
    (b : ¬ c → AM σ α) :
    f <$> (if h : c then a h else b h) = if h : c then f <$> a h else f <$> b h := by
  split <;> rfl

omit [IndCtx σ] in
theorem map_fail' {α β : Type} (f : α → β) (e : CheckError) :
    f <$> (fail e : AM σ α) = fail e := rfl

omit [IndCtx σ] in
theorem ite_bind' {α β : Type} (c : Prop) [Decidable c] (a b : AM σ α) (k : α → AM σ β) :
    (if c then a else b) >>= k = if c then a >>= k else b >>= k := by
  split <;> rfl

omit [IndCtx σ] in
theorem dite_bind' {α β : Type} (c : Prop) [Decidable c] (a : c → AM σ α) (b : ¬ c → AM σ α)
    (k : α → AM σ β) :
    (if h : c then a h else b h) >>= k = if h : c then a h >>= k else b h >>= k := by
  split <;> rfl

omit [IndCtx σ] in
theorem fail_bind' {α β : Type} (e : CheckError) (k : α → AM σ β) :
    (fail e : AM σ α) >>= k = fail e := rfl

omit [IndCtx σ] in
/-- A bind whose first program succeeds runs the continuation from there. -/
theorem bind_run_of_ok {α β : Type} {x : AM σ α} {k : α → AM σ β} {s s1 : σ} {a : α}
    (h : x s = .ok (a, s1)) : (x >>= k) s = k a s1 := by
  show (do let (a, s) ← x s; k a s) = _
  rw [h]; rfl

omit [IndCtx σ] in
/-- A successful bind, decomposed. -/
theorem bind_run_ok_inv {α β : Type} {x : AM σ α} {k : α → AM σ β} {s s' : σ} {b : β}
    (h : (x >>= k) s = .ok (b, s')) : ∃ a s1, x s = .ok (a, s1) ∧ k a s1 = .ok (b, s') := by
  change (do let (a, s) ← x s; k a s) = _ at h
  cases hx : x s with
  | error e => rw [hx] at h; exact nomatch h
  | ok p =>
    obtain ⟨a, s1⟩ := p
    rw [hx] at h
    exact ⟨a, s1, rfl, h⟩

omit [IndCtx σ] in
/-- A successful map, decomposed. -/
theorem map_run_ok_inv {α β : Type} {g : α → β} {x : AM σ α} {s s' : σ} {b : β}
    (h : (g <$> x) s = .ok (b, s')) : ∃ a, x s = .ok (a, s') ∧ b = g a := by
  change (do let (a, s) ← x s; pure (g a, s)) = _ at h
  cases hx : x s with
  | error e => rw [hx] at h; exact nomatch h
  | ok p =>
    obtain ⟨a, s1⟩ := p
    rw [hx] at h
    simp only [pure, Except.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨a, rfl, rfl⟩

omit [IndCtx σ] in
/-- A map of a successful program succeeds. -/
theorem map_run_of_ok {α β : Type} {g : α → β} {x : AM σ α} {s s' : σ} {a : α}
    (h : x s = .ok (a, s')) : (g <$> x) s = .ok (g a, s') := by
  change (do let (a, s) ← x s; pure (g a, s)) = _
  rw [h]; rfl

/-! ## `nestCtors`: the accumulator is a prefix -/

/-! ## `nestCtors` over a concatenation -/

/-! ## `nestCtors` returns one output per constructor -/

/-! ## The root frame from one flat run -/

end ConLecheX86.Prove.F11.NestN
