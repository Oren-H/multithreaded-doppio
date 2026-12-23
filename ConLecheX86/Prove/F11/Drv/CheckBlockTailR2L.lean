-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.M4b.BlockTail

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L

variable {σ : Type}

/-! ## Running an `AM` block, inverted -/

/-- An accepting bind is two accepting halves. -/
theorem bind_ok {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {b : β}
    (h : (x >>= f) s = .ok (b, s')) :
    ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok p =>
    obtain ⟨a, s₁⟩ := p
    intro h
    exact ⟨a, s₁, rfl, h⟩

/-- `pure`, inverted. -/
theorem pure_ok {α : Type} {a b : α} {s s' : σ}
    (h : (pure a : AM σ α) s = .ok (b, s')) : b = a ∧ s' = s := by
  have he : ((a, s) : α × σ) = (b, s') := Except.ok.inj h
  exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

/-- A `fail` never accepts. -/
theorem fail_ok {α : Type} {e : CheckError} {s s' : σ} {a : α}
    (h : (fail e : AM σ α) s = .ok (a, s')) : False := nomatch h

/-- A `fail` followed by anything never accepts. -/
theorem fail_bind_ok {α β : Type} {e : CheckError} {f : α → AM σ β} {s s' : σ} {b : β}
    (h : ((fail e : AM σ α) >>= f) s = .ok (b, s')) : False := by
  obtain ⟨_, _, h1, _⟩ := bind_ok h
  exact fail_ok h1

/-- An `if c then fail` before a join point: the join point accepts. -/
theorem jp_if_fail {α : Type} {c : Prop} [Decidable c] {e : CheckError} {jp : Unit → AM σ α}
    {s s' : σ} {v : α} (h : (if c then ((fail e : AM σ Unit) >>= jp) else jp ()) s = .ok (v, s')) :
    jp () s = .ok (v, s') := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact (fail_bind_ok h).elim
  · rw [ite_eq_right hc] at h; exact h

/-- An `unless c do fail` before a join point: the join point accepts. -/
theorem jp_unless_fail {α : Type} {c : Prop} [Decidable c] {e : CheckError} {jp : Unit → AM σ α}
    {s s' : σ} {v : α} (h : (if c then jp () else ((fail e : AM σ Unit) >>= jp)) s = .ok (v, s')) :
    jp () s = .ok (v, s') := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact h
  · rw [ite_eq_right hc] at h; exact (fail_bind_ok h).elim

/-- An `if c then (unless ← B do fail)` before a join point: the join point accepts, at some state. -/
theorem jp_if_unless_fail {α : Type} {c : Prop} [Decidable c] {B : AM σ Bool} {e : CheckError}
    {jp : Unit → AM σ α} {s s' : σ} {v : α}
    (h : (if c then (B >>= fun l => if l = true then jp () else ((fail e : AM σ Unit) >>= jp))
      else jp ()) s = .ok (v, s')) :
    ∃ t, jp () t = .ok (v, s') := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h
    obtain ⟨_, s₁, _, h⟩ := bind_ok h
    exact ⟨s₁, jp_unless_fail h⟩
  · rw [ite_eq_right hc] at h
    exact ⟨s, h⟩

variable [IndCtx σ]

/-! ## 1. `classRecTysOk` -/

/-! ## 2. `classRecsRulesOk` -/

/-! ## 3. `genRecCheck` and `checkBlockRec` -/

end ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L
