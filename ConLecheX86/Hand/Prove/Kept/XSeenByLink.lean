import ConLecheX86.Hand.Prove.Kept.XSeenBy
import ConLecheX86.Prove.Kept.ModelX
import ConLecheX86.Hand.Model.SeenBy

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Kept
open ConLecheX86.Hand.Model.SeenBy (markOf markOf_lt seenByAns seenByPut markStays xSeenByH xSeenByH_run)

namespace ConLecheX86.Hand.Prove.Kept.XSeenBy

theorem whnfP_recOf (t : XImg) (r : Nat) : (t.recOf r).whnfP.isSome = decide (t.recAt r 0 ≠ 0) := by
  show (dec32 (t.recAt r 0)).isSome = _
  rw [dec32_def]
  by_cases h : t.recAt r 0 = 0
  · simp only [h, ↓reduceIte, Option.isSome_none, ne_eq, not_true_eq_false, decide_false]
  · simp only [h, ↓reduceIte, Option.isSome_some, ne_eq, not_false_eq_true, decide_true]

/-- The model's record of a key whose probe stops at a filled slot. -/
theorem xrec_hit {s : RState} {t : XImg} (hr : XRel s t) {h : Nat} (hh : h < 2 ^ 32) (hz : t.slot (t.stop h) ≠ 0#64) :
    s.xrec[h]? = some (t.recOf (hi32 (t.slot (t.stop h)))) := by
  rw [hr.map h hh, hr.inv.find_of_stop hr.ok hz]; rfl

/-- The model has no record of a key whose probe stops at an empty slot. -/
theorem xrec_none {s : RState} {t : XImg} (hr : XRel s t) {h : Nat} (hh : h < 2 ^ 32) (hz : t.slot (t.stop h) = 0#64) :
    s.xrec[h]? = none := by
  rw [hr.map h hh, XImg.find_none_of_stop hz]; rfl

/-- **`kr_x_seen_by` answers the model's mark.** -/
theorem ans_eq_seenByAns {s : RState} {t : XImg} (hr : XRel s t) {us : List (BitVec 32)} {h : Nat} (i : Nat)
    (hh : h < 2 ^ 32) (hn : ConLecheX86.F2.Prove.Kept.nres us h = !s.store.resBit h) :
    ans ⟨us, t, h, i⟩ = seenByAns s h i := by
  cases hb : s.store.resBit h with
  | false =>
    have hn1 : ConLecheX86.F2.Prove.Kept.nres us h = true := by simp only [hn, hb, Bool.not_false]
    rw [ans_nres (x := ⟨us, t, h, i⟩) hn1]
    simp only [seenByAns, hb, Bool.false_eq_true, ↓reduceIte]
  | true =>
    have hn0 : ConLecheX86.F2.Prove.Kept.nres us h = false := by simp only [hn, hb, Bool.not_true]
    by_cases hz : t.slot (t.stop h) = 0#64
    · have htop := hr.top
      have hiff : (t.count < t.limit ∧ t.top < t.rlim) ↔
          (s.xrec.size < 2 ^ s.xLog / 2 ∧ s.xrec.size + 1 < s.xRecLim) := by
        rw [hr.size, ← hr.limit, ← hr.rlim]; omega
      simp only [seenByAns, hb, ↓reduceIte, xrec_none hr hh hz]
      by_cases hc : t.count < t.limit ∧ t.top < t.rlim
      · rw [ans_new (x := ⟨us, t, h, i⟩) hn0 hz hc, if_pos (hiff.mp hc)]
      · rw [ans_full (x := ⟨us, t, h, i⟩) hn0 hz hc, if_neg (fun h' => hc (hiff.mpr h'))]
    · rw [ans_hit (x := ⟨us, t, h, i⟩) hn0 hz]
      simp only [seenByAns, hb, ↓reduceIte, xrec_hit hr hh hz, whnfP_recOf, decide_eq_true_eq]
      rfl

/-- **The image after `kr_x_seen_by` stands for the model's state after `xSeenByH`.** -/
theorem rel_seenByPut {s : RState} {t : XImg} (hr : XRel s t) {us : List (BitVec 32)} {h : Nat} (i : Nat)
    (hh : h < 2 ^ 32) (hne : h ≠ 0) (hn : ConLecheX86.F2.Prove.Kept.nres us h = !s.store.resBit h) :
    XRel (seenByPut s h i) (after ⟨us, t, h, i⟩) := by
  cases hb : s.store.resBit h with
  | false =>
    have hn1 : ConLecheX86.F2.Prove.Kept.nres us h = true := by simp only [hn, hb, Bool.not_false]
    rw [after_nres (x := ⟨us, t, h, i⟩) hn1]
    simp only [seenByPut, hb, Bool.false_eq_true, false_and, ↓reduceIte]
    exact hr
  | true =>
    have hn0 : ConLecheX86.F2.Prove.Kept.nres us h = false := by simp only [hn, hb, Bool.not_true]
    by_cases hz : t.slot (t.stop h) = 0#64
    · have hs : markStays s h = false := by simp only [markStays, xrec_none hr hh hz]
      rw [after_empty (x := ⟨us, t, h, i⟩) hn0 hz]
      simp only [seenByPut, hb, hs, and_self, ↓reduceIte]
      exact hr.putMark hh hne (markOf_lt i)
    · have hs : markStays s h = (decide (t.recAt (hi32 (t.slot (t.stop h))) 0 ≠ 0) ||
          t.recAt (hi32 (t.slot (t.stop h))) 7 != 0) := by
        simp only [markStays, xrec_hit hr hh hz, whnfP_recOf]
        rfl
      by_cases h0 : t.recAt (hi32 (t.slot (t.stop h))) 0 = 0
      · by_cases h7 : t.recAt (hi32 (t.slot (t.stop h))) 7 = 0
        · have hs' : markStays s h = false := by rw [hs, h0, h7]; rfl
          rw [after_first (x := ⟨us, t, h, i⟩) hn0 h0 h7]
          simp only [seenByPut, hb, hs', and_self, ↓reduceIte]
          exact hr.putMark hh hne (markOf_lt i)
        · have hs' : markStays s h = true := by
            rw [hs, bne_iff_ne.mpr h7, Bool.or_true]
          rw [after_kept (x := ⟨us, t, h, i⟩) hz (Or.inr h7)]
          simp only [seenByPut, hs', Bool.true_eq_false, and_false, ↓reduceIte]
          exact hr
      · have hs' : markStays s h = true := by
          rw [hs, decide_eq_true h0, Bool.true_or]
        rw [after_kept (x := ⟨us, t, h, i⟩) hz (Or.inl h0)]
        simp only [seenByPut, hs', Bool.true_eq_false, and_false, ↓reduceIte]
        exact hr

end ConLecheX86.Hand.Prove.Kept.XSeenBy
