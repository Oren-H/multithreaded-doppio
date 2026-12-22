import ConLecheX86.M4a.ResWalk

open ConLecheX86.Model

namespace ConLecheX86.Prove.Kept.Fresh

/-- Every handle that entered lies below `c`. -/
def Below (vis vis' : HSet) (c : Nat) : Prop := ∀ y : Nat, vis'.contains y = true → vis.contains y = true ∨ y < c

theorem Below.refl (vis : HSet) (c : Nat) : Below vis vis c := fun _ hy => Or.inl hy

theorem Below.trans {a b d : HSet} {c c' : Nat} (h1 : Below a b c) (h2 : Below b d c') :
    Below a d (max c c') := fun y hy =>
  (h2 y hy).elim (fun hb => (h1 y hb).elim Or.inl (fun hl => Or.inr (by omega))) (fun hl => Or.inr (by omega))

theorem Below.mono {a b : HSet} {c c' : Nat} (h1 : Below a b c) (hle : c ≤ c') : Below a b c' := fun y hy =>
  (h1 y hy).elim Or.inl (fun hl => Or.inr (by omega))

theorem Below.insert {a b : HSet} {h : Nat} (h1 : Below a b h) : Below a (b.insert h) (h + 1) := by
  intro y hy
  rw [Std.HashSet.contains_insert] at hy
  rcases Bool.or_eq_true_iff.mp hy with hy | hy
  · have e : @Eq Nat h y := beq_iff_eq.mp hy
    exact Or.inr (by omega)
  · exact (h1 y hy).elim Or.inl (fun hl => Or.inr (by omega))

theorem seqW_eq {σ : Type} {r : Option (Bool × σ)} {k : σ → Option (Bool × σ)} {p : Bool × σ}
    (h : seqW r k = some p) :
    (∃ s, r = some (false, s) ∧ p = (false, s)) ∨ (∃ s, r = some (true, s) ∧ k s = some p) := by
  rcases r with _ | ⟨b, s⟩
  · simp [seqW] at h
  · cases b
    · left; simp only [seqW] at h; exact ⟨s, rfl, (Option.some.inj h).symm⟩
    · right; exact ⟨s, rfl, h⟩

/-- The goal of an arm outside the shortcut. -/
abbrev ArmG (vis vis' : HSet) (h : Nat) (b : Bool) : Prop := Below vis vis' (h + 1) ∧ vis'.contains h = b

theorem fin_true {vis s vis' : HSet} {h : Nat} {b : Bool} (hs : Below vis s h)
    (hres : some (true, s.insert h) = some (b, vis')) : ArmG vis vis' h b := by
  cases hres
  refine ⟨hs.insert, ?_⟩
  simp [Std.HashSet.contains_insert]

theorem fin_false {vis vis' : HSet} {h : Nat} {b : Bool} (hvis : vis.contains h = false)
    (hres : some (false, vis) = some (b, vis')) : ArmG vis vis' h b := by
  cases hres
  exact ⟨Below.refl _ _, hvis⟩

theorem seqW_step {vis vis' : HSet} {h : Nat} {b : Bool} {r : Option (Bool × HSet)}
    {k : HSet → Option (Bool × HSet)} (hvis : vis.contains h = false)
    (hr : ∀ b s, r = some (b, s) → Below vis s h)
    (hk : ∀ s, Below vis s h → k s = some (b, vis') → ArmG vis vis' h b)
    (hres : seqW r k = some (b, vis')) : ArmG vis vis' h b := by
  rcases seqW_eq hres with ⟨s, hs, hp⟩ | ⟨s, hs, hks⟩
  · have hb := hr false s hs
    obtain ⟨hb1, hb2⟩ := Prod.mk.inj hp
    rw [hb1, hb2]
    refine ⟨hb.mono (by omega), ?_⟩
    cases hc : s.contains h
    · rfl
    · exact absurd ((hb h hc).resolve_right (by omega)) (by rw [hvis]; decide)
  · exact hk s (hr true s hs) hks

/-- **Only handles at most the walked node enter the visited set** (any base). -/
theorem crGo_below {st : Store} {V : EnvV} {lN : Bool} {lS : Bool × Bool} {base : HSet} :
    ∀ (h : Nat) (vis vis' : HSet) (b : Bool),
      crGo st V lN lS base h vis = some (b, vis') →
        Below vis vis' (h + 1) ∧ (base.contains h = false → vis'.contains h = b) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro vis vis' b hres
  have sub : ∀ c : Nat, c < h → ∀ s0, Below vis s0 h → ∀ b s, crGo st V lN lS base c s0 = some (b, s) →
      Below vis s h := fun c hc s0 h0 b s hs =>
    (h0.trans (ih c hc s0 s b hs).1).mono (by omega)
  rw [crGo] at hres
  split at hres
  · rename_i hc
    cases hres
    refine ⟨Below.refl _ _, fun hb => ?_⟩
    rw [hb, Bool.false_or] at hc
    exact hc
  · rename_i hc
    have hvis : vis.contains h = false := by
      cases hv : vis.contains h
      · rfl
      · rw [hv, Bool.or_true] at hc; exact absurd rfl hc
    suffices hg : ArmG vis vis' h b from ⟨hg.1, fun _ => hg.2⟩
    have r0 := Below.refl vis h
    split at hres
    · exact fin_true r0 hres
    · exact fin_true r0 hres
    · split at hres
      · exact fin_true r0 hres
      · exact fin_false hvis hres
    · split at hres
      · exact fin_true r0 hres
      · exact fin_false hvis hres
    · split at hres
      · exact fin_true r0 hres
      · exact fin_false hvis hres
    ·
      split at hres
      · rename_i hty
        exact seqW_step hvis (sub _ hty vis r0) (fun s hs hk => fin_true hs hk) hres
      · cases hres
    ·
      split at hres
      · split at hres
        · rename_i hf ha
          exact seqW_step hvis (sub _ hf vis r0) (fun s hs hk =>
            seqW_step hvis (sub _ ha s hs) (fun s2 hs2 hk2 => fin_true hs2 hk2) hk) hres
        · cases hres
      · cases hres
    ·
      split at hres
      · split at hres
        · rename_i hf ha
          exact seqW_step hvis (sub _ hf vis r0) (fun s hs hk =>
            seqW_step hvis (sub _ ha s hs) (fun s2 hs2 hk2 => fin_true hs2 hk2) hk) hres
        · cases hres
      · cases hres
    ·
      split at hres
      · split at hres
        · rename_i hf ha
          exact seqW_step hvis (sub _ hf vis r0) (fun s hs hk =>
            seqW_step hvis (sub _ ha s hs) (fun s2 hs2 hk2 => fin_true hs2 hk2) hk) hres
        · cases hres
      · cases hres
    ·
      split at hres
      · split at hres
        · split at hres
          · rename_i h1 h2 h3
            exact seqW_step hvis (sub _ h1 vis r0) (fun s hs hk =>
              seqW_step hvis (sub _ h2 s hs) (fun s2 hs2 hk2 =>
                seqW_step hvis (sub _ h3 s2 hs2) (fun s3 hs3 hk3 => fin_true hs3 hk3) hk2) hk) hres
          · cases hres
        · cases hres
      · cases hres
    ·
      split at hres
      · split at hres
        · rename_i _ he
          exact seqW_step hvis (sub _ he vis r0) (fun s hs hk => fin_true hs hk) hres
        · cases hres
      · exact fin_false hvis hres
    · cases hres

/-- **The root's answer is its membership afterwards** (empty base). -/
theorem crGo_root {st : Store} {V : EnvV} {lN : Bool} {lS : Bool × Bool} {h : Nat} {vis vis' : HSet} {b : Bool}
    (hres : crGo st V lN lS {} h vis = some (b, vis')) : vis'.contains h = b :=
  (crGo_below h vis vis' b hres).2 (by simp)

end ConLecheX86.Prove.Kept.Fresh
