import ConLecheX86.M3a.RM
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Gen.OpenIf

namespace ConLecheX86.F2.Prove.F5.InstList
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5 ConLecheX86.Prove.F5.InstList

open ConLecheX86.Model ConLeche

/-- The two walks agree at every prefix `k` and handle `h`, for both entry points (go and enter);
strong induction on `k`, then on `h` (the lexicographic order the definitions terminate by). -/
theorem instList_instRev_both (p : MemoPolicy) (vs : Array Handle) :
    ∀ k h : Nat,
      (∀ d s, instListGoF2 p vs k h d s = instRevGoF2 p vs.reverse vs.size k h d s) ∧
      (∀ d s, instListEnterF2 p vs k h d s = instRevEnterF2 p vs.reverse vs.size k h d s) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k IHk =>
  intro h
  induction h using Nat.strongRecOn with
  | _ h IHh =>
  have IHe : ∀ c, c < h → ∀ d s,
      instListEnterF2 p vs k c d s = instRevEnterF2 p vs.reverse vs.size k c d s :=
    fun c hc => (IHh c hc).2
  have hgo : ∀ d s, instListGoF2 p vs k h d s = instRevGoF2 p vs.reverse vs.size k h d s := by
    intro d s
    unfold instListGoF2 instRevGoF2
    generalize s.st.viewE? h = v
    rcases v with _ | v
    · rfl
    rcases v with i | _ | _ | _ | ⟨f, a⟩ | ⟨ty, b⟩ | ⟨ty, b⟩ | ⟨ty, x, b⟩ | _ | _ | ⟨sn, ix, e⟩
    ·
      dsimp only
      by_cases hb : i < d
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hb), ite_eq_left_of_eq_true _ _ (eq_true hb)]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hb), ite_eq_right_of_eq_false _ _ (eq_false hb)]
      by_cases hj : i - d < k
      · rw [dite_eq_left_of_eq_true (eq_true hj), dite_eq_left_of_eq_true (eq_true hj)]
        by_cases hlt : i - d < vs.size
        · have hlt' : i - d < vs.size ∧ vs.size ≤ vs.reverse.size := ⟨hlt, by simp⟩
          rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true hlt')]
          have hidx : vs.size - 1 - (vs.size - 1 - (i - d)) = i - d := by omega
          have hw : vs.reverse[vs.size - 1 - (i - d)]'(by simp; omega) = vs[i - d] := by
            simp only [Array.getElem_reverse, hidx]
          rw [hw, (IHk (i - d) hj vs[i - d]).1 d]
          rfl
        · have hlt' : ¬ (i - d < vs.size ∧ vs.size ≤ vs.reverse.size) := fun hh => hlt hh.1
          rw [dite_eq_right_of_eq_false (eq_false hlt), dite_eq_right_of_eq_false (eq_false hlt')]
      · rw [dite_eq_right_of_eq_false (eq_false hj), dite_eq_right_of_eq_false (eq_false hj)]
    · rfl
    · rfl
    · rfl
    ·
      dsimp only
      by_cases hf : f < h
      · by_cases ha : a < h
        · simp only [dite_eq_left_of_eq_true (eq_true hf), dite_eq_left_of_eq_true (eq_true ha), IHe f hf, IHe a ha]
          rfl
        · simp only [dite_eq_left_of_eq_true (eq_true hf), dite_eq_right_of_eq_false (eq_false ha)]
      · simp only [dite_eq_right_of_eq_false (eq_false hf)]
    ·
      dsimp only
      by_cases ht : ty < h
      · by_cases hb : b < h
        · simp only [dite_eq_left_of_eq_true (eq_true ht), dite_eq_left_of_eq_true (eq_true hb), IHe ty ht, IHe b hb]
          rfl
        · simp only [dite_eq_left_of_eq_true (eq_true ht), dite_eq_right_of_eq_false (eq_false hb)]
      · simp only [dite_eq_right_of_eq_false (eq_false ht)]
    ·
      dsimp only
      by_cases ht : ty < h
      · by_cases hb : b < h
        · simp only [dite_eq_left_of_eq_true (eq_true ht), dite_eq_left_of_eq_true (eq_true hb), IHe ty ht, IHe b hb]
          rfl
        · simp only [dite_eq_left_of_eq_true (eq_true ht), dite_eq_right_of_eq_false (eq_false hb)]
      · simp only [dite_eq_right_of_eq_false (eq_false ht)]
    ·
      dsimp only
      by_cases ht : ty < h
      · by_cases hx : x < h
        · by_cases hb : b < h
          · simp only [dite_eq_left_of_eq_true (eq_true ht), dite_eq_left_of_eq_true (eq_true hx), dite_eq_left_of_eq_true (eq_true hb), IHe ty ht, IHe x hx, IHe b hb]
            rfl
          · simp only [dite_eq_left_of_eq_true (eq_true ht), dite_eq_left_of_eq_true (eq_true hx), dite_eq_right_of_eq_false (eq_false hb)]
        · simp only [dite_eq_left_of_eq_true (eq_true ht), dite_eq_right_of_eq_false (eq_false hx)]
      · simp only [dite_eq_right_of_eq_false (eq_false ht)]
    · rfl
    · rfl
    ·
      dsimp only
      by_cases he : e < h
      · simp only [dite_eq_left_of_eq_true (eq_true he), IHe e he]
        rfl
      · simp only [dite_eq_right_of_eq_false (eq_false he)]
  refine ⟨hgo, ?_⟩
  intro d s
  unfold instListEnterF2 instRevEnterF2
  rw [hgo d s]

/-- **(2) The list substitution is the Rev range substitution of the reversed list over its whole range.** -/
theorem instListW_eq_instRevRangeW (p : MemoPolicy) (st : Store) (e : Handle) (vs : Array Handle) (d : Nat) :
    instListWF2 p st e vs d = instRevRangeWF2 p st e vs.reverse 0 vs.size d := by
  have hn : min vs.size vs.reverse.size = vs.size := by simp
  unfold instListWF2 instRevRangeWF2
  dsimp only
  rw [hn, Nat.sub_zero, (instList_instRev_both p vs vs.size e).1 d]
  rfl

end ConLecheX86.F2.Prove.F5.InstList
