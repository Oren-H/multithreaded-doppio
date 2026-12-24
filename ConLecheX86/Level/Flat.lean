module

public import ConLecheX86.Level.Exact
public import ConLecheX86.Level.FlatDef

@[expose] public section

namespace ConLecheX86.Level.Flat
open ConLeche ConLeche.Level

/-- The leaves with their offsets; none where an imax stands. -/
def leaves (s : Nat) : Level → Option (List (Option Name × Nat))
  | .zero => some [(none, s)]
  | .param x => some [(some x, s)]
  | .succ a => leaves (s + 1) a
  | .max a b => match leaves s a, leaves s b with
    | some L, some R => some (L ++ R)
    | _, _ => none
  | .imax _ _ => none

/-- A leaf's value. -/
def val (φ : Name → Nat) (p : Option Name × Nat) : Nat := (match p.1 with | none => 0 | some x => φ x) + p.2

/-- **A level's value is its largest leaf's.** -/
theorem eval_leaves (φ : Name → Nat) : ∀ {l : Level} {s : Nat} {L : List (Option Name × Nat)}, leaves s l = some L →
    (∀ p ∈ L, val φ p ≤ eval φ l + s) ∧ ∃ p ∈ L, val φ p = eval φ l + s
  | .zero, s, L, h => by cases h; simp [val, eval]
  | .param x, s, L, h => by cases h; simp [val, eval]
  | .succ a, s, L, h => by
    have := eval_leaves φ (l := a) (s := s + 1) h
    simp only [eval]
    rwa [Nat.add_assoc, Nat.add_comm 1 s]
  | .max a b, s, L, h => by
    simp only [leaves] at h
    split at h
    · rename_i A B hA hB
      cases h
      obtain ⟨a1, p, hp, ep⟩ := eval_leaves φ hA
      obtain ⟨b1, q, hq, eq⟩ := eval_leaves φ hB
      simp only [eval]
      refine ⟨fun r hr => ?_, ?_⟩
      · rcases List.mem_append.1 hr with hr | hr
        · have := a1 r hr; omega
        · have := b1 r hr; omega
      · rcases Nat.le_total (eval φ a) (eval φ b) with hle | hle
        · exact ⟨q, List.mem_append.2 (.inr hq), by omega⟩
        · exact ⟨p, List.mem_append.2 (.inl hp), by omega⟩
    · cases h
  | .imax _ _, _, _, h => by cases h

theorem ParamLe.of_lt {L R : List (Option Name × Nat)} {n : Nat} (hn : ∀ x s, (some x, s) ∈ L → s < n)
    (h : ∀ k < n, ∀ x, Has L x k → Has R x k) : ParamLe L R :=
  fun x k hk => have ⟨s, hs, hle⟩ := hk; h k (Nat.lt_of_le_of_lt hle (hn x s hs)) x hk

/-- An offset bounds all of a list. -/
theorem exists_bound : ∀ L : List (Option Name × Nat), ∃ N, ∀ p ∈ L, p.2 ≤ N
  | [] => ⟨0, fun _ h => by cases h⟩
  | a :: L => have ⟨N, hN⟩ := exists_bound L
    ⟨N + a.2, fun p hp => by rcases List.mem_cons.1 hp with rfl | hp; omega; have := hN p hp; omega⟩

/-- **The order of two levels without an imax.** -/
theorem le_iff {l r : Level} {L R : List (Option Name × Nat)} (hl : leaves 0 l = some L) (hr : leaves 0 r = some R) :
    (∀ φ, eval φ l ≤ eval φ r) ↔ ConstLe L R ∧ ParamLe L R := by
  constructor
  · intro h
    refine ⟨fun p hp => ?_, fun x k ⟨s, hs, hk⟩ => ?_⟩
    · obtain ⟨q, hq, eq⟩ := (eval_leaves (fun _ => 0) hr).2
      have h1 := (eval_leaves (fun _ => 0) hl).1 p hp
      have h2 := h fun _ => 0
      have hv : ∀ p : Option Name × Nat, val (fun _ => 0) p = p.2 := fun p => by unfold val; split <;> simp
      rw [hv] at h1 eq
      exact ⟨q, hq, by omega⟩
    · obtain ⟨N, hN⟩ := exists_bound R
      let φ : Name → Nat := fun y => if y = x then N + 1 else 0
      obtain ⟨q, hq, eq⟩ := (eval_leaves φ hr).2
      have h1 := (eval_leaves φ hl).1 _ hs
      have h2 := h φ
      have hx : φ x = N + 1 := by simp [φ]
      have hqN := hN q hq
      obtain ⟨o, m⟩ := q
      simp only [val, hx] at h1 eq hqN
      cases o with
      | none => simp only at eq; omega
      | some y =>
        by_cases hy : y = x
        · subst hy; simp only [hx] at eq; exact ⟨m, hq, by omega⟩
        · have : φ y = 0 := by simp [φ, hy]
          simp only [this] at eq; omega
  · rintro ⟨hc, hp⟩ φ
    obtain ⟨⟨o, s⟩, hm, em⟩ := (eval_leaves φ hl).2
    cases o with
    | none =>
      obtain ⟨q, hq, hle⟩ := hc _ hm
      have h1 := (eval_leaves φ hr).1 q hq
      simp only [val] at em h1 hle
      omega
    | some x =>
      obtain ⟨s', hs', hle⟩ := hp x s ⟨s, hm, Nat.le_refl _⟩
      have h1 := (eval_leaves φ hr).1 _ hs'
      simp only [val] at em h1
      omega

open Classical in
/-- **The test is con-leche's `leq`.** -/
theorem leq_eq {l r : Level} {L R : List (Option Name × Nat)} (hl : leaves 0 l = some L) (hr : leaves 0 r = some R) :
    leq l r = decide (ConstLe L R ∧ ParamLe L R) := by
  rw [Bool.eq_iff_iff, leq_iff, le_iff hl hr, decide_eq_true_iff]

/-- What stands on the walk's stack, as leaves: each level with its offset. -/
def pending : List (Level × Nat) → Option (List (Option Name × Nat))
  | [] => some []
  | (l, s) :: S => match leaves s l, pending S with
    | some A, some B => some (A ++ B)
    | _, _ => none

theorem pending_max (a b : Level) (s : Nat) (S : List (Level × Nat)) :
    pending ((.max a b, s) :: S) = pending ((a, s) :: (b, s) :: S) := by
  simp only [pending, leaves]
  cases leaves s a <;> cases leaves s b <;> cases pending S <;> simp

/-- The parameters of `N` have offsets below 8. -/
def Low (N : List (Option Name × Nat)) : Prop := ∀ x s, (some x, s) ∈ N → s < 8

/-- **What the walk ends with**: the leaves noted before and those of what stood on its stack. -/
theorem walk_spec : ∀ (S : List (Level × Nat)) (n : Nat) (N : List (Option Name × Nat)) (P : List Name) {L : List (Option Name × Nat)} {P' : List Name},
    walk S n N P = some (L, P') → Low N → (∃ Q, pending S = some Q ∧ ∀ p, p ∈ L ↔ p ∈ N ∨ p ∈ Q) ∧ Low L
  | [], n, N, P, L, P', h, hN => by
    rw [walk] at h; cases h
    exact ⟨⟨[], rfl, fun p => by simp⟩, hN⟩
  | (.zero, s) :: S, n, N, P, L, P', h, hN => by
    rw [walk] at h
    obtain ⟨⟨Q, hQ, hp⟩, hL⟩ := walk_spec S n _ P h (fun x s' hm => by
      rcases List.mem_cons.1 hm with e | e
      · cases e
      · exact hN x s' e)
    refine ⟨⟨(none, s) :: Q, by simp only [pending, leaves, hQ]; rfl, fun p => ?_⟩, hL⟩
    rw [hp]; simp only [List.mem_cons]
    exact ⟨fun h => by rcases h with (h | h) | h <;> simp [h], fun h => by rcases h with h | h | h <;> simp [h]⟩
  | (.param x, s) :: S, n, N, P, L, P', h, hN => by
    rw [walk] at h
    split at h
    · cases h
    · rename_i hs
      have hN' : Low ((some x, s) :: N) := fun y s' hm => by
        rcases List.mem_cons.1 hm with e | e
        · cases e; omega
        · exact hN y s' e
      have key : ∀ P1, walk S n ((some x, s) :: N) P1 = some (L, P') →
          (∃ Q, pending ((.param x, s) :: S) = some Q ∧ ∀ p, p ∈ L ↔ p ∈ N ∨ p ∈ Q) ∧ Low L := fun P1 h1 => by
        obtain ⟨⟨Q, hQ, hp⟩, hL⟩ := walk_spec S n _ P1 h1 hN'
        refine ⟨⟨(some x, s) :: Q, by simp only [pending, leaves, hQ]; rfl, fun p => ?_⟩, hL⟩
        rw [hp]; simp only [List.mem_cons]
        exact ⟨fun h => by rcases h with (h | h) | h <;> simp [h], fun h => by rcases h with h | h | h <;> simp [h]⟩
      split at h
      · exact key _ h
      · split at h
        · cases h
        · exact key _ h
  | (.succ a, s) :: S, n + 1, N, P, L, P', h, hN => by
    rw [walk] at h
    rw [show pending ((.succ a, s) :: S) = pending ((a, s + 1) :: S) by simp only [pending, leaves]]
    exact walk_spec _ n N P h hN
  | (.max a b, s) :: S, n + 1, N, P, L, P', h, hN => by
    rw [walk] at h
    rw [pending_max]
    exact walk_spec _ n N P h hN
  | (.succ _, _) :: _, 0, _, _, _, _, h, _ => by rw [walk] at h; cases h
  | (.max _ _, _) :: _, 0, _, _, _, _, h, _ => by rw [walk] at h; cases h
  | (.imax _ _, _) :: _, _, _, _, _, _, h, _ => by rw [walk] at h; cases h
termination_by S n => (n, S.length)

/-- A side's walk from its level alone. -/
theorem walk_side {l : Level} {P P' : List Name} {L : List (Option Name × Nat)} (h : walk [(l, 0)] 600 [] P = some (L, P')) :
    (∃ Q, leaves 0 l = some Q ∧ ∀ p, p ∈ L ↔ p ∈ Q) ∧ Low L := by
  obtain ⟨⟨Q, hQ, hp⟩, hL⟩ := walk_spec _ _ _ _ h (fun _ _ h => by cases h)
  refine ⟨⟨Q, ?_, fun p => by rw [hp]; simp⟩, hL⟩
  simp only [pending] at hQ
  cases hl : leaves 0 l with
  | none => rw [hl] at hQ; cases hQ
  | some A => rw [hl] at hQ; simpa using hQ

/-! ## The answer as a number: a function of the two levels -/

theorem ConstLe.congr {L L' R R' : List (Option Name × Nat)} (h1 : ∀ p, p ∈ L ↔ p ∈ L') (h2 : ∀ p, p ∈ R ↔ p ∈ R') : ConstLe L R ↔ ConstLe L' R' := by
  simp only [ConstLe, h1, h2]

theorem ParamLe.congr {L L' R R' : List (Option Name × Nat)} (h1 : ∀ p, p ∈ L ↔ p ∈ L') (h2 : ∀ p, p ∈ R ↔ p ∈ R') : ParamLe L R ↔ ParamLe L' R' := by
  simp only [ParamLe, Has, h1, h2]

theorem constLe_iff {L R : List (Option Name × Nat)} : constLe L R = true ↔ ConstLe L R := by
  simp only [constLe, ConstLe, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]

theorem paramLe_iff {L R : List (Option Name × Nat)} : paramLe L R = true ↔ ParamLe L R := by
  constructor
  · intro h x k hk
    obtain ⟨s, hs, hle⟩ := hk
    have h1 := List.all_eq_true.1 h _ hs
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨q1, q2⟩, hq, he, hl⟩ := h1
    dsimp only at he hl
    subst he
    exact ⟨q2, hq, Nat.le_trans hle hl⟩
  · intro h
    refine List.all_eq_true.2 fun p hp => ?_
    obtain ⟨p1, p2⟩ := p
    cases p1 with
    | none => rfl
    | some x =>
      obtain ⟨s, hs, hle⟩ := h x p2 ⟨p2, hp, Nat.le_refl _⟩
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨(some x, s), hs, rfl, hle⟩

theorem ite_toNat (n : Nat) {a b : Prop} {_ : Decidable a} {_ : Decidable b} (h : a ↔ b) : (if a then n else 0) = n * (decide b).toNat := by
  by_cases hb : b
  · rw [if_pos (h.2 hb), decide_eq_true hb]; exact (Nat.mul_one n).symm
  · rw [if_neg fun ha => hb (h.1 ha), decide_eq_false hb]; rfl

open Classical in
theorem flatCode_some {l r : Level} {L R : List (Option Name × Nat)} {P P' : List Name} (hl : walk [(l, 0)] 600 [] [] = some (L, P))
    (hr : walk [(r, 0)] 600 [] P = some (R, P')) :
    flatCode l r = 4 + (if ConstLe L R ∧ ParamLe L R then 1 else 0) + (if ConstLe R L ∧ ParamLe R L then 2 else 0) := by
  have e : ∀ (A B : List (Option Name × Nat)), (constLe A B && paramLe A B) = decide (ConstLe A B ∧ ParamLe A B) := fun A B => by
    rw [Bool.eq_iff_iff, Bool.and_eq_true, constLe_iff, paramLe_iff, decide_eq_true_eq]
  unfold flatCode
  rw [hl]; dsimp only
  rw [hr]; dsimp only
  rw [e, e, ← Nat.one_mul (decide (ConstLe L R ∧ ParamLe L R)).toNat, ← ite_toNat 1 Iff.rfl, ← ite_toNat 2 Iff.rfl]

theorem flatCode_none {l r : Level} (hl : walk [(l, 0)] 600 [] [] = none) : flatCode l r = 0 := by
  unfold flatCode
  rw [hl]

theorem flatCode_none' {l r : Level} {L : List (Option Name × Nat)} {P : List Name} (hl : walk [(l, 0)] 600 [] [] = some (L, P))
    (hr : walk [(r, 0)] 600 [] P = none) : flatCode l r = 0 := by
  unfold flatCode
  rw [hl]; dsimp only
  rw [hr]

/-- **An answer is con-leche's.** -/
theorem flatCode_eq {l r : Level} (h : flatCode l r ≠ 0) :
    flatCode l r = 4 + (leq l r).toNat + 2 * (leq r l).toNat := by
  cases hl : walk [(l, 0)] 600 [] [] with
  | none => exact absurd (flatCode_none hl) h
  | some p =>
    obtain ⟨L, P⟩ := p
    cases hr : walk [(r, 0)] 600 [] P with
    | none => exact absurd (flatCode_none' hl hr) h
    | some p =>
      obtain ⟨R, P'⟩ := p
      obtain ⟨⟨A, hA, hLA⟩, -⟩ := walk_side hl
      obtain ⟨⟨B, hB, hRB⟩, -⟩ := walk_side hr
      rw [flatCode_some hl hr, leq_eq hA hB, leq_eq hB hA, ite_toNat 1 (and_congr (ConstLe.congr hLA hRB) (ParamLe.congr hLA hRB)),
        ite_toNat 2 (and_congr (ConstLe.congr hRB hLA) (ParamLe.congr hRB hLA)), Nat.one_mul]

/-- Both directions at once are con-leche's `isEquiv`. -/
theorem isEquiv_eq_leq (l r : Level) : isEquiv l r = (leq l r && leq r l) := by
  rw [Bool.eq_iff_iff, isEquiv_iff, Bool.and_eq_true, leq_iff, leq_iff]
  exact ⟨fun h => ⟨fun φ => Nat.le_of_eq (h φ), fun φ => Nat.le_of_eq (h φ).symm⟩, fun h φ => Nat.le_antisymm (h.1 φ) (h.2 φ)⟩

end ConLecheX86.Level.Flat
