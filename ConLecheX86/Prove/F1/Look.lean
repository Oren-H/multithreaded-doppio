import ConLecheX86.Prove.F1.IdMaps
import ConLecheX86.M5.Renum

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Parse

namespace ConLecheX86.Prove.F1

/-- An id is bound: below the capacity, its word not 0. -/
def Bnd (cells : List (BitVec 32)) (cap i : Nat) : Prop := i < cap ∧ cells.getD i 0#32 ≠ 0#32

/-- **What a map gives to a routine that only looks up.** -/
structure Look (a : Array Handle) (w : Nat → Nat) (cells : List (BitVec 32)) (cap : Nat) : Prop where
  len : cap ≤ cells.length
  look : ∀ i, cells.getD i 0#32 ≠ 0#32 → lk a (w i) = .ok (cells.getD i 0#32).toNat

variable {a : Array Handle} {w : Nat → Nat} {cells : List (BitVec 32)} {cap : Nat}

theorem lk_inv {i : Nat} {h : Handle} (e : lk a i = .ok h) : i < a.size ∧ a.getD i 0 = h := by
  unfold lk at e
  cases hq : a[i]? with
  | none => rw [hq] at e; cases e
  | some v =>
    rw [hq] at e; cases e
    obtain ⟨hi, hv⟩ := Array.getElem?_eq_some_iff.mp hq
    exact ⟨hi, by simp [Array.getD, hi, hv]⟩

/-- The place is one of the values', and the value there is the word. -/
theorem Look.at (h : Look a w cells cap) {i : Nat} (hb : Bnd cells cap i) : w i < a.size ∧ a.getD (w i) 0 = (cells.getD i 0#32).toNat :=
  lk_inv (h.look i hb.2)

/-- **A list of ids**: the model's look-ups of the renumbered list are the words. -/
theorem Look.mapM (h : Look a w cells cap) : ∀ (l : List (BitVec 64)), (∀ i (hi : i < l.length), Bnd cells cap (l[i]).toNat) →
    ((l.map BitVec.toNat).map w).mapM (lk a) = .ok (l.map fun id => (cells.getD id.toNat 0#32).toNat)
  | [], _ => rfl
  | id :: l, hb => by
    have h0 := h.look id.toNat (hb 0 (by simp)).2
    have ih := Look.mapM h l fun i hi => hb (i + 1) (Nat.succ_lt_succ hi)
    simp only [List.map_cons, List.mapM_cons, h0, ih]
    rfl

/-- `cmpq cap, i; jae` not taken. -/
theorem below_of {i : BitVec 64} {cap : Nat} (hc : cap ≤ 2 ^ 32) (h : i.ult (BitVec.ofNat 64 cap) = true) : i.toNat < cap := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h; omega

/-- `testl e, e; je` not taken, on a loaded word. -/
theorem word_ne {v : BitVec 32} (h : (v == 0#32) = false) : v ≠ 0#32 := by simpa using h

/-- The word tested is the word of the id. -/
theorem bnd_of {v : BitVec 64} (hv4 : (v * 4#64).toNat = 4 * v.toNat) (h1 : v.toNat < cap) (h : (cells.getD ((v * 4#64).toNat / 4) 0#32 == 0#32) = false) :
    Bnd cells cap v.toNat :=
  ⟨h1, by rw [hv4, show 4 * v.toNat / 4 = v.toNat by omega] at h; exact word_ne h⟩

/-- The handle that a map cell holds, as the code reads it. -/
theorem cell_word {v : BitVec 64} (hv4 : (v * 4#64).toNat = 4 * v.toNat) :
    (BitVec.setWidth 64 (cells.getD ((v * 4#64).toNat / 4) 0#32)).toNat = (cells.getD v.toNat 0#32).toNat := by
  rw [hv4, show 4 * v.toNat / 4 = v.toNat by omega, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (cells.getD v.toNat 0#32).isLt; omega)]

end ConLecheX86.Prove.F1
