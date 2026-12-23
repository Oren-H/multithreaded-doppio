-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.Level.Core
public import ConLeche.Verify.Level

public section

namespace ConLecheX86.Level

open ConLeche (Level Name)
open ConLeche.Level (eval subst substFn eval_subst)

theorem eval_combining (φ : Name → Nat) (l r : Level) :
    eval φ (combining l r) = Max.max (eval φ l) (eval φ r) := by
  fun_induction combining with grind [eval]

theorem eval_simplify (φ : Name → Nat) (l : Level) :
    eval φ (simplify l) = eval φ l := by
  fun_induction simplify with grind [eval, eval_combining]

/-- What `leqCore fuel l r diff = some true` says. -/
@[expose] def Sem (l r : Level) (diff : Int) : Prop :=
  ∀ φ : Name → Nat, (eval φ l : Int) ≤ eval φ r + diff

theorem bind_and_some_true {x y : Option Bool}
    (h : (do if ← x then y else pure false : Option Bool) = some true) :
    x = some true ∧ y = some true := by
  cases x with
  | none => simp_all [Bind.bind, Option.bind]
  | some b => cases b <;> simp_all [Bind.bind, Option.bind, Pure.pure]

theorem bind_or_some_true {x y : Option Bool}
    (h : (do if ← x then pure true else y : Option Bool) = some true) :
    x = some true ∨ y = some true := by
  cases x with
  | none => simp_all [Bind.bind, Option.bind]
  | some b => cases b <;> simp_all [Bind.bind, Option.bind, Pure.pure]

/-- Point update of an assignment. -/
@[expose] def upd (φ : Name → Nat) (p : Name) (v : Nat) : Name → Nat :=
  fun n => if p = n then v else φ n

theorem eval_subst_single (φ : Name → Nat) (p : Name) (v : Level) (l : Level) :
    eval φ (subst [p] [v] l) = eval (upd φ p (eval φ v)) l := by
  rw [eval_subst]
  have h : substFn φ [p] [v] = upd φ p (eval φ v) := by
    funext n; simp [substFn, upd]
  rw [h]

/-- An inequality that holds in both cases of a parameter, zero and a successor, holds. -/
theorem sem_of_split {p : Name} {l r : Level} {diff : Int}
    (s0 : Sem (simplify (subst [p] [.zero] l)) (simplify (subst [p] [.zero] r)) diff)
    (ss : Sem (simplify (subst [p] [.succ (.param p)] l)) (simplify (subst [p] [.succ (.param p)] r)) diff) :
    Sem l r diff := by
  intro φ
  by_cases hp : φ p = 0
  · have := s0 (upd φ p 0)
    rw [eval_simplify, eval_simplify, eval_subst_single, eval_subst_single] at this
    have hupd : upd (upd φ p 0) p (eval (upd φ p 0) Level.zero) = φ := by
      funext n; simp only [upd, eval]; split <;> simp_all
    rw [hupd] at this
    exact this
  · obtain ⟨k, hk⟩ : ∃ k, φ p = k + 1 := ⟨φ p - 1, by omega⟩
    have := ss (upd φ p k)
    rw [eval_simplify, eval_simplify, eval_subst_single, eval_subst_single] at this
    have hupd : upd (upd φ p k) p (eval (upd φ p k) (Level.succ (Level.param p))) = φ := by
      funext n; simp only [upd, eval]; split <;> simp_all
    rw [hupd] at this
    exact this

/-- `byCases` is sound for an arbitrary split parameter. -/
theorem byCases_sound {fuel : Nat}
    (ih : ∀ l r diff, leqCore fuel l r diff = some true → Sem l r diff)
    {p : Name} {l r : Level} {diff : Int}
    (h : byCases fuel p l r diff = some true) : Sem l r diff := by
  unfold byCases at h
  obtain ⟨h0, hs⟩ := bind_and_some_true h
  exact sem_of_split (ih _ _ _ h0) (ih _ _ _ hs)

theorem eval_imax_imax (φ : Name → Nat) (a x y : Level) :
    eval φ (Level.imax a (.imax x y)) = eval φ (Level.max (.imax a y) (.imax x y)) := by
  simp only [eval]; grind

theorem eval_imax_max (φ : Name → Nat) (a x y : Level) :
    eval φ (Level.imax a (.max x y)) = eval φ (Level.max (.imax a x) (.imax a y)) := by
  simp only [eval]; grind

/-- Soundness of `leqCore` (with `rest`, `imaxRules`, `byCases`):
a `some true` verdict means `l ≤ r + diff` under every assignment. -/
theorem leqCore_sound : ∀ {fuel : Nat} {l r : Level} {diff : Int},
    leqCore fuel l r diff = some true → Sem l r diff := by
  intro fuel
  induction fuel with
  | zero => intro l r diff h; simp [leqCore] at h
  | succ fuel ih =>
    have imaxRules_sound : ∀ {l r diff}, imaxRules fuel l r diff = some true → Sem l r diff := by
      intro l r diff h
      unfold imaxRules at h
      split at h
      · exact byCases_sound (fun _ _ _ => ih) h
      · exact byCases_sound (fun _ _ _ => ih) h
      · intro φ; have H := ih h φ; rw [eval_imax_imax]; exact H
      · intro φ; have H := ih h φ; rw [eval_simplify] at H; rw [eval_imax_max]; exact H
      · intro φ; have H := ih h φ; rw [eval_imax_imax]; exact H
      · intro φ; have H := ih h φ; rw [eval_simplify] at H; rw [eval_imax_max]; exact H
      · simp at h
    have rest_sound : ∀ {l r diff}, rest fuel l r diff = some true → Sem l r diff := by
      intro l r diff h
      unfold rest at h
      split at h
      · simp only [Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, hd⟩ := h
        intro φ; omega
      · simp at h
      · simp only [Option.some.injEq, decide_eq_true_eq] at h
        intro φ; simp only [eval]; omega
      · intro φ; have H := ih h φ; simp only [eval]; push_cast; omega
      · intro φ; have H := ih h φ; simp only [eval] at H ⊢; push_cast at H ⊢; omega
      · obtain ⟨h1, h2⟩ := bind_and_some_true h
        intro φ; have H1 := ih h1 φ; have H2 := ih h2 φ
        simp only [eval] at H1 H2 ⊢; omega
      · rcases bind_or_some_true h with h1 | h1 <;>
          { intro φ; have H := ih h1 φ; simp only [eval] at H ⊢; omega }
      · rcases bind_or_some_true h with h1 | h1 <;>
          { intro φ; have H := ih h1 φ; simp only [eval] at H ⊢; omega }
      · split at h
        · split at h
          · subst_eqs
            rename_i hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            obtain ⟨⟨rfl, rfl⟩, hd⟩ := hcond
            intro φ; omega
          · exact imaxRules_sound h
        · exact imaxRules_sound h
    intro l r diff h
    unfold leqCore at h
    split at h
    · next hc =>
      obtain ⟨rfl, hd⟩ := hc
      intro φ; simp only [eval]; omega
    · split at h
      · simp at h
      · exact rest_sound h

end ConLecheX86.Level
