import ConLecheX86.Hand.Prove.Kept.XSeen
import ConLecheX86.Prove.Kept.ModelX
import ConLecheX86.Hand.Model.ProjLazy

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Kept
open ConLecheX86.Hand.Model.ProjLazy (seenAns seenPut xSeenH xSeenH_run)

namespace ConLecheX86.Hand.Prove.Kept.XSeen

/-- **`kr_x_seen` answers the model's mark.** -/
theorem ans_eq_seenAns {s : RState} {t : XImg} (hr : XRel s t) {us : List (BitVec 32)} {h : Nat}
    (hh : h < 2 ^ 32) (hn : ConLecheX86.F2.Prove.Kept.nres us h = !s.store.resBit h) :
    ans ⟨us, t, h⟩ = seenAns s h := by
  cases hb : s.store.resBit h with
  | false =>
    have hn1 : ConLecheX86.F2.Prove.Kept.nres us h = true := by simp only [hn, hb, Bool.not_false]
    rw [ans_nres (x := ⟨us, t, h⟩) hn1]
    simp only [seenAns, hb, Bool.false_eq_true, ↓reduceIte]
  | true =>
    have hn0 : ConLecheX86.F2.Prove.Kept.nres us h = false := by simp only [hn, hb, Bool.not_true]
    have hok := hr.ok
    have hinv := hr.inv
    by_cases hz : t.slot (t.stop h) = 0#64
    · have hfh : t.find h = none := XImg.find_none_of_stop hz
      have hsh : s.xrec[h]? = none := by rw [hr.map h hh, hfh]; rfl
      have htop := hr.top
      have hiff : (t.count < t.limit ∧ t.top < t.rlim) ↔
          (s.xrec.size < 2 ^ s.xLog / 2 ∧ s.xrec.size + 1 < s.xRecLim) := by
        rw [hr.size, ← hr.limit, ← hr.rlim]; omega
      simp only [seenAns, hb, ↓reduceIte, hsh]
      by_cases hc : t.count < t.limit ∧ t.top < t.rlim
      · rw [ans_new (x := ⟨us, t, h⟩) hn0 hz hc, if_pos (hiff.mp hc)]
      · rw [ans_full (x := ⟨us, t, h⟩) hn0 hz hc, if_neg (fun h' => hc (hiff.mpr h'))]
    · have hf0 : t.find h = some (t.stop h) := hinv.find_of_stop hok hz
      have hsh : s.xrec[h]? = some (t.recOf (hi32 (t.slot (t.stop h)))) := by rw [hr.map h hh, hf0]; rfl
      rw [ans_hit (x := ⟨us, t, h⟩) hn0 hz]
      simp only [seenAns, hb, ↓reduceIte, hsh]
      all_goals rfl

/-- **The image after `kr_x_seen` stands for the model's state after `xSeenH`.** -/
theorem rel_seenPut {s : RState} {t : XImg} (hr : XRel s t) {us : List (BitVec 32)} {h : Nat}
    (hh : h < 2 ^ 32) (h0 : h ≠ 0) (hn : ConLecheX86.F2.Prove.Kept.nres us h = !s.store.resBit h) :
    XRel (seenPut s h) (after ⟨us, t, h⟩) := by
  cases hb : s.store.resBit h with
  | false =>
    have hn1 : ConLecheX86.F2.Prove.Kept.nres us h = true := by simp only [hn, hb, Bool.not_false]
    rw [after_nres (x := ⟨us, t, h⟩) hn1]
    simp only [seenPut, hb, Bool.false_eq_true, ↓reduceIte]
    exact hr
  | true =>
    have hn0 : ConLecheX86.F2.Prove.Kept.nres us h = false := by simp only [hn, hb, Bool.not_true]
    rw [after_clear (x := ⟨us, t, h⟩) hn0]
    simp only [seenPut, hb, ↓reduceIte]
    exact hr.putSeen hh h0

end ConLecheX86.Hand.Prove.Kept.XSeen
