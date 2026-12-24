import ConLecheX86.F2.Store.Tables2
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.Prove.Walk.Memo
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

namespace ConLecheX86.Hand.Kept.SlotTab

def IsSlot (l : List (BitVec 64)) (j : Nat) : Prop := 2 * j + 1 < l.length

def kW (l : List (BitVec 64)) (j : Nat) : BitVec 64 := l.getD (2 * j) 0#64

def aW (l : List (BitVec 64)) (j : Nat) : BitVec 64 := l.getD (2 * j + 1) 0#64

def aRes (w : BitVec 64) : BitVec 32 := w.setWidth 32

def aMark (w : BitVec 64) : BitVec 32 := (w >>> 32).setWidth 32

def ansW (w : BitVec 64) (res : BitVec 32) : BitVec 64 := putW w 0 .W32 res

theorem aRes_ansW (w : BitVec 64) (res : BitVec 32) : aRes (ansW w res) = res := ConLecheX86.Prove.Walk.lo_putW0 w res

def putKA (l : List (BitVec 64)) (j : Nat) (key a : BitVec 64) : List (BitVec 64) := (l.set (2 * j) key).set (2 * j + 1) a

theorem length_putKA (l : List (BitVec 64)) (j : Nat) (key a : BitVec 64) : (putKA l j key a).length = l.length := by
  simp only [putKA, List.length_set]

theorem isSlot_putKA {l : List (BitVec 64)} {j i : Nat} {key a : BitVec 64} : IsSlot (putKA l j key a) i ↔ IsSlot l i := by
  unfold IsSlot; rw [length_putKA]

theorem getD_set (l : List (BitVec 64)) (i j : Nat) (v : BitVec 64) : (l.set i v).getD j 0#64 = if i = j ∧ i < l.length then v else l.getD j 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases hl : i < l.length
    · simp [hl]
    · simp [hl]
  · simp [h]

section
variable {l : List (BitVec 64)} {j i : Nat}

theorem kW_put_self (hj : IsSlot l j) (key a : BitVec 64) : kW (putKA l j key a) j = key := by
  unfold IsSlot at hj
  unfold kW putKA
  rw [getD_set, ite_eq_right (by lia), getD_set, ite_eq_left ⟨rfl, by lia⟩]

theorem kW_put_ne (h : i ≠ j) (key a : BitVec 64) : kW (putKA l j key a) i = kW l i := by
  unfold kW putKA
  rw [getD_set, ite_eq_right (by lia), getD_set, ite_eq_right (by lia)]

theorem aW_put_self (hj : IsSlot l j) (key a : BitVec 64) : aW (putKA l j key a) j = a := by
  unfold aW putKA
  rw [getD_set, ite_eq_left ⟨rfl, by rw [List.length_set]; exact hj⟩]

theorem aW_put_ne (h : i ≠ j) (key a : BitVec 64) : aW (putKA l j key a) i = aW l i := by
  unfold aW putKA
  rw [getD_set, ite_eq_right (by lia), getD_set, ite_eq_right (by lia)]

end

theorem getD_zeros (n j : Nat) : (List.replicate n (0#64 : BitVec 64)).getD j 0#64 = 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem kW_zeros (n j : Nat) : kW (List.replicate n 0#64) j = 0#64 := getD_zeros n _

theorem aW_zeros (n j : Nat) : aW (List.replicate n 0#64) j = 0#64 := getD_zeros n _

/-! ## The cells -/

def hole (A : BitVec 64) (l : List (BitVec 64)) (j : Nat) : SepProp :=
  (A ↦₆₄* l.take (2 * j)) ∗ ((A + BitVec.ofNat 64 (16 * j + 16)) ↦₆₄* l.drop (2 * j + 2))

theorem shift (A : BitVec 64) {a b c : Nat} (h : a + b = c) : A + BitVec.ofNat 64 a + BitVec.ofNat 64 b = A + BitVec.ofNat 64 c := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, h]

theorem tab_open {A X X' : BitVec 64} {l : List (BitVec 64)} {j : Nat} (h : IsSlot l j) (hX : X = A + BitVec.ofNat 64 (16 * j)) (hX' : X' = X + 8#64) :
    (A ↦₆₄* l) = (X ↦₆₄ kW l j) ∗ (X' ↦₆₄ aW l j) ∗ hole A l j := by
  unfold IsSlot at h
  have e : l = l.take (2 * j) ++ (kW l j :: aW l j :: l.drop (2 * j + 2)) := by
    conv => lhs; rw [← List.take_append_drop (2 * j) l]
    congr 1
    rw [List.drop_eq_getElem_cons (by lia), List.drop_eq_getElem_cons (by lia)]
    simp only [kW, aW, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 2 * j < l.length by lia), List.getElem?_eq_getElem h, Option.getD_some]
  have hl : (l.take (2 * j)).length = 2 * j := by rw [List.length_take]; lia
  conv => lhs; rw [e]
  rw [ConLecheX86.WordArrays.pointsToWords64_append, hl, pointsToWords64_cons, pointsToWords64_cons, hole, show 8 * (2 * j) = 16 * j by lia, ← hX, ← hX']
  have a2 : X' + 8#64 = A + BitVec.ofNat 64 (16 * j + 16) := by
    rw [hX', hX]
    exact (congrArg (· + 8#64) (shift A rfl)).trans (shift A (by lia))
  rw [a2]
  ac_rfl

theorem hole_put (A : BitVec 64) (l : List (BitVec 64)) (j : Nat) (key a : BitVec 64) : hole A (putKA l j key a) j = hole A l j := by
  have h1 : (putKA l j key a).take (2 * j) = l.take (2 * j) := by
    apply List.ext_getElem?
    intro i
    simp only [putKA, List.getElem?_take, List.getElem?_set, List.length_set]
    split
    · rw [ite_eq_right (by lia), ite_eq_right (by lia)]
    · rfl
  have h2 : (putKA l j key a).drop (2 * j + 2) = l.drop (2 * j + 2) := by
    apply List.ext_getElem?
    intro i
    simp only [putKA, List.getElem?_drop, List.getElem?_set, List.length_set]
    rw [ite_eq_right (by lia), ite_eq_right (by lia)]
  unfold hole
  rw [h1, h2]

theorem tab_put {A X X' : BitVec 64} {l : List (BitVec 64)} {j : Nat} (h : IsSlot l j) (hX : X = A + BitVec.ofNat 64 (16 * j)) (hX' : X' = X + 8#64)
    (key a : BitVec 64) : (A ↦₆₄* putKA l j key a) = (X ↦₆₄ key) ∗ (X' ↦₆₄ a) ∗ hole A l j := by
  rw [tab_open (isSlot_putKA.mpr h) hX hX', hole_put, kW_put_self h, aW_put_self h]

theorem tab_wr [XHost] {A X X' : BitVec 64} {n : Nat} {j : Nat} (hw : WrOK A (8 * n)) (h : 2 * j + 1 < n) (hX : X = A + BitVec.ofNat 64 (16 * j)) (hX' : X' = X + 8#64) :
    WrOK X 8 ∧ WrOK X' 8 := by
  have h0 := hw.sub (16 * j) 8 (by lia)
  have h1 := hw.sub (16 * j + 8) 8 (by lia)
  have e : X' = A + BitVec.ofNat 64 (16 * j + 8) := by rw [hX', hX]; exact shift A rfl
  rw [e, hX]
  exact ⟨h0, h1⟩

section
variable {l : List (BitVec 64)} {j m : Nat}

theorem kW_take (h : j < m) : kW (l.take (2 * m)) j = kW l j := by
  unfold kW
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (show 2 * j < 2 * m by lia)]

theorem aW_take (h : j < m) : aW (l.take (2 * m)) j = aW l j := by
  unfold aW
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (show 2 * j + 1 < 2 * m by lia)]

theorem kW_drop (h : m ≤ j) : kW (l.drop (2 * m)) (j - m) = kW l j := by
  unfold kW
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, show 2 * m + 2 * (j - m) = 2 * j by lia]

theorem aW_drop (h : m ≤ j) : aW (l.drop (2 * m)) (j - m) = aW l j := by
  unfold aW
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, show 2 * m + (2 * (j - m) + 1) = 2 * j + 1 by lia]

theorem take_putKA (key a : BitVec 64) : (putKA l j key a).take (2 * m) = putKA (l.take (2 * m)) j key a := by
  unfold putKA; rw [List.take_set, List.take_set]

theorem drop_putKA_front (h : j < m) (key a : BitVec 64) : (putKA l j key a).drop (2 * m) = l.drop (2 * m) := by
  apply List.ext_getElem?
  intro i
  simp only [putKA, List.getElem?_drop, List.getElem?_set, List.length_set]
  rw [ite_eq_right (by lia), ite_eq_right (by lia)]

theorem take_putKA_back (h : m ≤ j) (key a : BitVec 64) : (putKA l j key a).take (2 * m) = l.take (2 * m) := by
  apply List.ext_getElem?
  intro i
  simp only [putKA, List.getElem?_take, List.getElem?_set, List.length_set]
  split
  · rw [ite_eq_right (by lia), ite_eq_right (by lia)]
  · rfl

theorem drop_putKA (h : m ≤ j) (key a : BitVec 64) : (putKA l j key a).drop (2 * m) = putKA (l.drop (2 * m)) (j - m) key a := by
  apply List.ext_getElem?
  intro i
  simp only [putKA, List.getElem?_drop, List.getElem?_set, List.length_set, List.length_drop]
  by_cases h1 : 2 * j + 1 = 2 * m + i
  · rw [if_pos h1, if_pos (show 2 * (j - m) + 1 = i by lia)]
    by_cases h2 : 2 * j + 1 < l.length
    · rw [if_pos (by lia), if_pos (by lia)]
    · rw [if_neg (by lia), if_neg (by lia)]
  · rw [if_neg h1, if_neg (show ¬ 2 * (j - m) + 1 = i by lia)]
    by_cases h3 : 2 * j = 2 * m + i
    · rw [if_pos h3, if_pos (show 2 * (j - m) = i by lia)]
      by_cases h2 : 2 * j < l.length
      · rw [if_pos (by lia), if_pos (by lia)]
      · rw [if_neg (by lia), if_neg (by lia)]
    · rw [if_neg h3, if_neg (show ¬ 2 * (j - m) = i by lia)]

end

end ConLecheX86.Hand.Kept.SlotTab
