import ConLecheX86.F2.Prove.F5c.LPModelT

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.F2.Prove.F5c.ILPTop

/-- Pair `j` of the lists is an identity pair at `st`: `vsL[j]` is the level node `param ksL[j]`. -/
def IdPair (st : Store) (ksL vsL : List Handle) (j : Nat) : Prop :=
  st.viewL? (vsL.getD j 0) = some (.param (ksL.getD j 0))

theorem lpIdPairs_true {st : Store} : ∀ {ks us : List Handle} {n : Nat}, ks.length = n → us.length = n →
    (∀ j, j < n → IdPair st ks us j) → lpIdPairs st ks us = true
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _ => rfl
  | k :: ks, u :: us, n, hk, hu, h => by
    have h0 := h 0 (by simp at hk; omega)
    unfold IdPair at h0
    simp only [List.getD_cons_zero] at h0
    unfold lpIdPairs
    rw [h0]
    simp only [beq_self_eq_true, Bool.true_and]
    exact lpIdPairs_true (n := n - 1) (by simp at hk; omega) (by simp at hu; omega)
      (fun j hj => by
        have := h (j + 1) (by simp at hk; omega)
        unfold IdPair at this ⊢
        simpa only [List.getD_cons_succ] using this)

theorem lpIdPairs_false {st : Store} : ∀ {ks us : List Handle} {n : Nat}, ks.length = n → us.length = n →
    (∃ j, j < n ∧ ¬ IdPair st ks us j) → lpIdPairs st ks us = false
  | [], _, n, hk, _, ⟨j, hj, _⟩ => by simp at hk; omega
  | _ :: _, [], n, hk, hu, ⟨j, hj, _⟩ => by simp at hk hu; omega
  | k :: ks, u :: us, n, hk, hu, ⟨j, hj, hn⟩ => by
    unfold lpIdPairs
    cases hv : st.viewL? u with
    | none => rfl
    | some l =>
      cases l with
      | param m =>
        simp only
        cases hb : (m == k)
        · rfl
        · simp only [Bool.true_and]
          have hmk : m = k := by simpa using hb
          cases j with
          | zero =>
            exfalso; apply hn
            unfold IdPair
            simp only [List.getD_cons_zero]
            rw [hv, hmk]
          | succ j =>
            exact lpIdPairs_false (n := n - 1) (by simp at hk; omega) (by simp at hu; omega)
              ⟨j, by simp at hk; omega, fun hj' => hn (by
                unfold IdPair at hj' ⊢
                simpa only [List.getD_cons_succ] using hj')⟩
      | _ => rfl

/-- The `hasLP` cutoff: `e` and the store. -/
theorem wt_cut {p : MemoPolicy} {st : Store} {ks us : List Handle} {e : Handle} (hl : st.hasLP e = false) :
    instLPWTF2 p st ks us e = some (e, st) := by
  unfold instLPWTF2; simp [hl]

end ConLecheX86.F2.Prove.F5c.ILPTop
