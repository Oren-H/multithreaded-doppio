-- Follows con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE) in part.
module

public import ConLecheX86.Level.Sound

public section

namespace ConLecheX86.Level

open ConLeche (Level Name)
open ConLeche.Level (eval subst)

/-- No `imax` in the level. -/
@[expose] def NoImax : Level → Prop
  | .zero | .param _ => True
  | .succ u => NoImax u
  | .max a b => NoImax a ∧ NoImax b
  | .imax _ _ => False

/-! ## `some false` of `leqCore` without an `imax` -/

theorem bind_and_some_false {x y : Option Bool}
    (h : (do if ← x then y else pure false : Option Bool) = some false) :
    x = some false ∨ y = some false := by
  cases x with
  | none => simp_all [Bind.bind, Option.bind]
  | some b => cases b <;> simp_all [Bind.bind, Option.bind, Pure.pure]

theorem bind_or_some_false {x y : Option Bool}
    (h : (do if ← x then pure true else y : Option Bool) = some false) :
    x = some false ∧ y = some false := by
  cases x with
  | none => simp_all [Bind.bind, Option.bind]
  | some b => cases b <;> simp_all [Bind.bind, Option.bind, Pure.pure]

/-- `zero` against a level without `imax`: the inequality fails where every parameter is zero. -/
theorem leqCore_zero_false : ∀ {fuel : Nat} {r : Level} {diff : Int}, NoImax r →
    leqCore fuel .zero r diff = some false → (eval (fun _ => 0) r : Int) + diff < 0 := by
  intro fuel
  induction fuel with
  | zero => intro r diff _ h; simp [leqCore] at h
  | succ fuel ih =>
    intro r diff hr h
    unfold leqCore at h
    split at h
    · simp at h
    · next hc =>
      have hd : diff < 0 := by simp at hc; omega
      cases r with
      | zero => simp only [eval]; omega
      | param x => simp only [eval]; omega
      | succ s =>
        simp only [reduceCtorEq, false_and, ↓reduceIte, rest] at h
        have := ih (r := s) hr h
        simp only [eval]; push_cast; omega
      | max x y =>
        simp only [reduceCtorEq, false_and, ↓reduceIte, rest] at h
        obtain ⟨h1, h2⟩ := bind_or_some_false h
        have := ih (r := x) hr.1 h1
        have := ih (r := y) hr.2 h2
        simp only [eval]; omega
      | imax _ _ => exact hr.elim

/-- The assignment with the value `N` at `a` and zero elsewhere. -/
@[expose] def single (a : Name) (N : Nat) : Name → Nat := fun n => if a = n then N else 0

/-- A parameter against a level without `imax`: the inequality fails where that parameter is large and every other one
zero. -/
theorem leqCore_param_false {a : Name} : ∀ {fuel : Nat} {r : Level} {diff : Int}, NoImax r →
    leqCore fuel (.param a) r diff = some false →
    ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N → (eval (single a N) r : Int) + diff < N := by
  intro fuel
  induction fuel with
  | zero => intro r diff _ h; simp [leqCore] at h
  | succ fuel ih =>
    intro r diff hr h
    unfold leqCore at h
    simp only [reduceCtorEq, false_and, ↓reduceIte] at h
    cases r with
    | zero => exact ⟨diff.toNat + 1, fun N hN => by simp only [eval]; omega⟩
    | param x =>
      simp only [reduceCtorEq, false_and, ↓reduceIte, rest, Option.some.injEq, Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at h
      refine ⟨diff.toNat + 1, fun N hN => ?_⟩
      simp only [eval, single]
      by_cases hax : a = x
      · have : ¬ diff ≥ 0 := by rcases h with h | h; exact absurd hax h; exact h
        simp only [hax, ↓reduceIte]; omega
      · simp only [hax, ↓reduceIte]; omega
    | succ s =>
      simp only [reduceCtorEq, false_and, ↓reduceIte, rest] at h
      obtain ⟨N₀, H⟩ := ih (r := s) hr h
      exact ⟨N₀, fun N hN => by have := H N hN; simp only [eval]; push_cast; omega⟩
    | max x y =>
      simp only [reduceCtorEq, false_and, ↓reduceIte, rest] at h
      obtain ⟨h1, h2⟩ := bind_or_some_false h
      obtain ⟨N₁, H1⟩ := ih (r := x) hr.1 h1
      obtain ⟨N₂, H2⟩ := ih (r := y) hr.2 h2
      refine ⟨Max.max N₁ N₂, fun N hN => ?_⟩
      have := H1 N (by omega)
      have := H2 N (by omega)
      simp only [eval]; omega
    | imax _ _ => exact hr.elim

/-- **Without an `imax`, `some false` of `leqCore` is right**: some assignment refutes `l ≤ r + diff`. -/
theorem leqCore_false : ∀ {fuel : Nat} {l r : Level} {diff : Int}, NoImax l → NoImax r →
    leqCore fuel l r diff = some false → ∃ φ, (eval φ r : Int) + diff < eval φ l := by
  intro fuel
  induction fuel with
  | zero => intro l r diff _ _ h; simp [leqCore] at h
  | succ fuel ih =>
    intro l r diff hl hr h
    cases l with
    | zero => exact ⟨_, by have := leqCore_zero_false hr h; simp only [eval]; omega⟩
    | param a =>
      obtain ⟨N₀, H⟩ := leqCore_param_false hr h
      exact ⟨single a N₀, by have := H N₀ (Nat.le_refl _); simpa only [eval, single, ↓reduceIte] using this⟩
    | imax _ _ => exact hl.elim
    | succ s =>
      unfold leqCore at h
      simp only [reduceCtorEq, false_and, ↓reduceIte] at h
      split at h
      · next hc =>
        obtain ⟨rfl, hd⟩ := hc
        exact ⟨fun _ => 0, by simp only [eval]; omega⟩
      · obtain ⟨φ, H⟩ := ih (l := s) (r := r) hl hr (by simpa only [rest] using h)
        exact ⟨φ, by simp only [eval]; push_cast; omega⟩
    | max a b =>
      unfold leqCore at h
      simp only [reduceCtorEq, false_and, ↓reduceIte] at h
      split at h
      · next hc =>
        obtain ⟨rfl, hd⟩ := hc
        exact ⟨fun _ => 0, by simp only [eval]; omega⟩
      · have key : ∀ r', NoImax r' → (∀ s, r' ≠ .succ s) → rest fuel (.max a b) r' diff = some false →
            ∃ φ, (eval φ r' : Int) + diff < eval φ (.max a b) := by
          intro r' hr' hns h'
          have h'' : (do if ← leqCore fuel a r' diff then leqCore fuel b r' diff else pure false : Option Bool)
              = some false := by
            cases r' with
            | succ s => exact absurd rfl (hns s)
            | _ => simpa only [rest] using h'
          rcases bind_and_some_false h'' with h1 | h1
          · obtain ⟨φ, H⟩ := ih hl.1 hr' h1
            exact ⟨φ, by simp only [eval]; omega⟩
          · obtain ⟨φ, H⟩ := ih hl.2 hr' h1
            exact ⟨φ, by simp only [eval]; omega⟩
        cases r with
        | succ s =>
          obtain ⟨φ, H⟩ := ih (l := .max a b) (r := s) hl hr (by simpa only [rest] using h)
          exact ⟨φ, by simp only [eval] at H ⊢; push_cast; omega⟩
        | zero => exact key _ hr (by simp) h
        | param _ => exact key _ hr (by simp) h
        | max _ _ => exact key _ hr (by simp) h
        | imax _ _ => exact hr.elim

/-! ## Simplified levels -/

/-- What `simplify` leaves: no side of a `max` is `zero`, not both are successors, and the right side of an `imax` is
neither `zero` nor a successor. -/
@[expose] def Simplified : Level → Prop
  | .zero | .param _ => True
  | .succ u => Simplified u
  | .max a b => Simplified a ∧ Simplified b ∧ a ≠ .zero ∧ b ≠ .zero ∧ ¬ ((∃ u, a = .succ u) ∧ ∃ v, b = .succ v)
  | .imax a b => Simplified a ∧ Simplified b ∧ b ≠ .zero ∧ ∀ v, b ≠ .succ v

theorem simplified_combining (l r : Level) (hl : Simplified l) (hr : Simplified r) :
    Simplified (combining l r) := by
  fun_induction combining with
  | case1 r => exact hr
  | case2 l _ => exact hl
  | case3 l r ih => exact ih hl hr
  | case4 l r h1 h2 h3 =>
    refine ⟨hl, hr, h1, h2, ?_⟩
    rintro ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
    exact h3 u v rfl rfl

theorem simplified_simplify (l : Level) : Simplified (simplify l) := by
  induction l with
  | zero => trivial
  | param n => trivial
  | succ l ih => exact ih
  | max l r ihl ihr => exact simplified_combining _ _ ihl ihr
  | imax l r ihl ihr =>
    simp only [simplify]
    split
    · exact ihr
    · split
      · trivial
      · next h => exact simplified_combining _ _ ihl (h ▸ ihr)
      · next h1 h2 => exact ⟨ihl, ihr, h1, h2⟩

theorem pivot_true_ne_none : ∀ {b : Level}, Simplified b → b ≠ .zero → (∀ v, b ≠ .succ v) → pivot true b ≠ none
  | .zero, _, h, _ => absurd rfl h
  | .succ v, _, _, h => absurd rfl (h v)
  | .param n, _, _, _ => by simp [pivot]
  | .max a b, ⟨ha, hb, ha0, hb0, hs⟩, _, _ => by
    by_cases hsa : ∃ u, a = .succ u
    · have := pivot_true_ne_none hb hb0 (fun v hv => hs ⟨hsa, v, hv⟩)
      simp [pivot, Option.or_eq_none_iff, this]
    · have := pivot_true_ne_none ha ha0 (fun v hv => hsa ⟨v, hv⟩)
      simp [pivot, Option.or_eq_none_iff, this]
  | .imax a b, ⟨_, hb, hb0, hbs⟩, _, _ => by
    have := pivot_true_ne_none hb hb0 hbs
    simp [pivot, Option.or_eq_none_iff, this]

/-- A simplified level without a parameter in guard position has no `imax`. -/
theorem noImax_of_pivot : ∀ {l : Level}, Simplified l → pivot false l = none → NoImax l
  | .zero, _, _ => trivial
  | .param _, _, _ => trivial
  | .succ u, hs, h => by
    have hs : Simplified u := hs
    have h : pivot false u = none := h
    exact noImax_of_pivot (l := u) hs h
  | .max a b, ⟨ha, hb, _⟩, h => by
    simp only [pivot, Option.or_eq_none_iff] at h
    exact ⟨noImax_of_pivot ha h.1, noImax_of_pivot hb h.2⟩
  | .imax a b, ⟨_, hb, hb0, hbs⟩, h => by
    simp only [pivot, Option.or_eq_none_iff] at h
    exact absurd h.1 (pivot_true_ne_none hb hb0 hbs)

/-! ## The split -/

theorem leqSplit_succ (fuel : Nat) (l r : Level) :
    leqSplit (fuel + 1) l r =
      match leqCore defaultFuel l r 0 with
      | none => none
      | some true => some true
      | some false =>
        match (pivot false l).or (pivot false r) with
        | none => some false
        | some p =>
          match leqSplit fuel (simplify (subst [p] [.zero] l)) (simplify (subst [p] [.zero] r)) with
          | some true =>
            leqSplit fuel (simplify (subst [p] [.succ (.param p)] l)) (simplify (subst [p] [.succ (.param p)] r))
          | o => o := by
  rw [leqSplit]; rfl

/-- **`some true` of the search is right**, for all levels. -/
theorem leqSplit_true : ∀ {fuel : Nat} {l r : Level}, leqSplit fuel l r = some true → Sem l r 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro l r h
    unfold leqSplit at h
    split at h
    · simp at h
    · next hc => exact leqCore_sound hc
    · split at h <;> simp at h
  | succ fuel ih =>
    intro l r h
    rw [leqSplit_succ] at h
    split at h
    · simp at h
    · next hc => exact leqCore_sound hc
    · split at h
      · simp at h
      · split at h
        · next h0 => exact sem_of_split (ih h0) (ih h)
        · next hn => exact absurd h hn

/-- **`some false` of the search is right** for simplified levels: some assignment refutes `l ≤ r`. -/
theorem leqSplit_false : ∀ {fuel : Nat} {l r : Level}, Simplified l → Simplified r →
    leqSplit fuel l r = some false → ∃ φ, eval φ r < eval φ l := by
  have leaf : ∀ {l r : Level}, Simplified l → Simplified r → leqCore defaultFuel l r 0 = some false →
      (pivot false l).or (pivot false r) = none → ∃ φ, eval φ r < eval φ l := by
    intro l r hl hr hc hp
    rw [Option.or_eq_none_iff] at hp
    obtain ⟨φ, H⟩ := leqCore_false (noImax_of_pivot hl hp.1) (noImax_of_pivot hr hp.2) hc
    exact ⟨φ, by omega⟩
  intro fuel
  induction fuel with
  | zero =>
    intro l r hl hr h
    unfold leqSplit at h
    split at h
    · simp at h
    · simp at h
    · next hc =>
      split at h
      · next hp => exact leaf hl hr hc hp
      · simp at h
  | succ fuel ih =>
    intro l r hl hr h
    rw [leqSplit_succ] at h
    split at h
    · simp at h
    · simp at h
    · next hc =>
      split at h
      · next hp => exact leaf hl hr hc hp
      · split at h
        · obtain ⟨φ, H⟩ := ih (simplified_simplify _) (simplified_simplify _) h
          rw [eval_simplify, eval_simplify, eval_subst_single, eval_subst_single] at H
          exact ⟨_, H⟩
        · obtain ⟨φ, H⟩ := ih (simplified_simplify _) (simplified_simplify _) h
          rw [eval_simplify, eval_simplify, eval_subst_single, eval_subst_single] at H
          exact ⟨_, H⟩

/-! ## The answers are con-leche's -/

/-- **`searchLe` answers as con-leche's `leq`**, wherever it answers. -/
theorem searchLe_eq {l r : Level} {b : Bool} (h : searchLe l r = some b) : ConLeche.Level.leq l r = b := by
  unfold searchLe at h
  cases b with
  | true =>
    rw [ConLeche.Level.leq_iff]
    intro φ
    have := leqSplit_true h φ
    rw [eval_simplify, eval_simplify] at this
    omega
  | false =>
    obtain ⟨φ, H⟩ := leqSplit_false (simplified_simplify _) (simplified_simplify _) h
    rw [eval_simplify, eval_simplify] at H
    rw [← Bool.not_eq_true, ConLeche.Level.leq_iff]
    exact fun hle => absurd (hle φ) (by omega)

/-- **`searchEq` answers as con-leche's `isEquiv`**, wherever it answers. -/
theorem searchEq_eq {l r : Level} {b : Bool} (h : searchEq l r = some b) : ConLeche.Level.isEquiv l r = b := by
  unfold searchEq at h
  split at h
  · next hb =>
    obtain rfl : true = b := by simpa [pure] using h
    exact ConLeche.Level.isEquiv_of_beq hb
  · split at h
    · next hs =>
      obtain rfl : true = b := by simpa [pure] using h
      rw [ConLeche.Level.isEquiv_iff]
      intro φ
      rw [← eval_simplify φ l, hs, eval_simplify]
    · cases b with
      | true =>
        obtain ⟨h1, h2⟩ := bind_and_some_true h
        have h1 := ConLeche.Level.leq_iff.1 (searchLe_eq h1)
        have h2 := ConLeche.Level.leq_iff.1 (searchLe_eq h2)
        exact ConLeche.Level.isEquiv_iff.2 fun φ => Nat.le_antisymm (h1 φ) (h2 φ)
      | false =>
        rw [← Bool.not_eq_true, ConLeche.Level.isEquiv_iff]
        intro he
        rcases bind_and_some_false h with h1 | h1
        · have := searchLe_eq h1
          rw [← Bool.not_eq_true, ConLeche.Level.leq_iff] at this
          exact this fun φ => Nat.le_of_eq (he φ)
        · have := searchLe_eq h1
          rw [← Bool.not_eq_true, ConLeche.Level.leq_iff] at this
          exact this fun φ => Nat.le_of_eq (he φ).symm

end ConLecheX86.Level
