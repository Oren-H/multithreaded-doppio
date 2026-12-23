import ConLecheX86.Prove.F11.Iota.Model

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.Prove.F11.Iota.ListEq

/-- The lists at `i = min |as| |bs|`: at least one is empty; the answer is whether the lengths agree. -/
theorem drop_end {as bs : List Handle} {i : Nat} (hi : i = min as.length bs.length) :
    (as.drop i = [] ∧ bs.drop i = [] ∧ as.length = bs.length) ∨
      (∃ b bs', as.drop i = [] ∧ bs.drop i = b :: bs' ∧ as.length ≠ bs.length) ∨
      (∃ a as', as.drop i = a :: as' ∧ bs.drop i = [] ∧ as.length ≠ bs.length) := by
  have l1 : (as.drop i).length = as.length - i := List.length_drop
  have l2 : (bs.drop i).length = bs.length - i := List.length_drop
  cases h1 : as.drop i with
  | nil =>
    cases h2 : bs.drop i with
    | nil =>
      rw [h1] at l1; rw [h2] at l2
      simp only [List.length_nil] at l1 l2
      exact Or.inl ⟨rfl, rfl, by omega⟩
    | cons b bs' =>
      rw [h1] at l1; rw [h2] at l2
      simp only [List.length_nil, List.length_cons] at l1 l2
      exact Or.inr (Or.inl ⟨b, bs', rfl, rfl, by omega⟩)
  | cons a as' =>
    cases h2 : bs.drop i with
    | nil =>
      rw [h1] at l1; rw [h2] at l2
      simp only [List.length_nil, List.length_cons] at l1 l2
      exact Or.inr (Or.inr ⟨a, as', rfl, rfl, by omega⟩)
    | cons b bs' =>
      rw [h1] at l1; rw [h2] at l2
      simp only [List.length_cons] at l1 l2
      omega

theorem lvl_end {I : IndCtx RState} {as bs : List Handle} {i : Nat} (hi : i = min as.length bs.length)
    (σ : RState) :
    (@listLvlEq RState I (as.drop i) (bs.drop i) : AM RState Bool) σ = .ok (decide (as.length = bs.length), σ) := by
  rcases drop_end hi with ⟨h1, h2, hl⟩ | ⟨b, bs', h1, h2, hl⟩ | ⟨a, as', h1, h2, hl⟩
  · rw [h1, h2, decide_eq_true hl]; rfl
  · rw [h1, h2, decide_eq_false hl]; rfl
  · rw [h1, h2, decide_eq_false hl]; rfl

theorem lvl_step {I : IndCtx RState} {as bs : List Handle} {i : Nat} (ha : i < as.length) (hb : i < bs.length) :
    (@listLvlEq RState I (as.drop i) (bs.drop i) : AM RState Bool) =
      (do if ← @lvlEq RState I coreWalkFuel as[i] bs[i] then
        @listLvlEq RState I (as.drop (i + 1)) (bs.drop (i + 1)) else pure false) := by
  rw [List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb]; rfl

end ConLecheX86.Prove.F11.Iota.ListEq
