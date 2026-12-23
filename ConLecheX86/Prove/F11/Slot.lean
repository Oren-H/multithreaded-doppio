import ConLecheX86.Prove.Store.WordsAt
import X86WP.Heap.Words
import ConLecheX86.Prove.Walk.Memo

open Kraken.X64

open X86WP X86WP.Heap SepProp ConLecheX86.Prove.Walk ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F11

/-- The area words outside slot `J / 16`. -/
def SlotRest (a : BitVec 64) (ws : List (BitVec 64)) (J : Nat) : SepProp :=
  (a ↦₆₄* ws.take (J / 8)) ∗ ((a + BitVec.ofNat 64 J + 16#64) ↦₆₄* ws.drop (J / 8 + 2))

theorem wGen_eq (ws : List (BitVec 64)) (j : Nat) : wGen ws j = (ws.getD (2 * j + 1) 0#64).extractLsb' 0 32 := by
  unfold wGen; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

theorem wRes_eq (ws : List (BitVec 64)) (j : Nat) : wRes ws j = (ws.getD (2 * j + 1) 0#64).extractLsb' 32 32 := by
  unfold wRes; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight]

private theorem drop_cons {ws : List (BitVec 64)} {i : Nat} (hi : i < ws.length) :
    ws.drop i = ws.getD i 0#64 :: ws.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- **The slot at byte `J` of the area as three cells** (`J = 16 j`): the key, the stamp, the result. -/
theorem slot_split (a : BitVec 64) (ws : List (BitVec 64)) {J : Nat} (h16 : J % 16 = 0)
    (hJ : J / 8 + 1 < ws.length) :
    (a ↦₆₄* ws) = ((a + BitVec.ofNat 64 J) ↦₆₄ wKey ws (J / 16)) ∗
      (((a + BitVec.ofNat 64 J + 8#64) ↦₃₂ wGen ws (J / 16)) ∗
        (((a + BitVec.ofNat 64 J + 12#64) ↦₃₂ wRes ws (J / 16)) ∗ SlotRest a ws J)) := by
  have e2 : 2 * (J / 16) = J / 8 := by omega
  rw [wGen_eq, wRes_eq, wKey, e2]
  rw [words_cell a ws (J / 8) (by omega)]
  have e8 : 8 * (J / 8) = J := by omega
  rw [e8, drop_cons (show J / 8 + 1 < ws.length from hJ), pointsToWords64_cons,
    pointsTo64_halves (a + BitVec.ofNat 64 J + 8#64)]
  have e12 : a + BitVec.ofNat 64 J + 8#64 + 4#64 = a + BitVec.ofNat 64 J + 12#64 := by
    rw [BitVec.add_assoc]; rfl
  have e16 : a + BitVec.ofNat 64 J + 8#64 + 8#64 = a + BitVec.ofNat 64 J + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [e12, e16, show J / 8 + 1 + 1 = J / 8 + 2 by omega]
  unfold SlotRest
  congr 1
  rw [sepConj_assoc, sepConj_left_comm]
  congr 1
  rw [sepConj_left_comm]

private theorem take_set_ge {α : Type} (l : List α) {i n : Nat} (h : n ≤ i) (v : α) :
    (l.set i v).take n = l.take n := by
  apply List.ext_getElem (by simp only [List.length_take, List.length_set])
  intro m h1 h2
  simp only [List.length_take, List.length_set] at h1
  simp only [List.getElem_take, List.getElem_set]
  split <;> first | omega | rfl

private theorem drop_set_lt {α : Type} (l : List α) {i n : Nat} (h : i < n) (v : α) :
    (l.set i v).drop n = l.drop n := by
  apply List.ext_getElem (by simp only [List.length_drop, List.length_set])
  intro m h1 h2
  simp only [List.getElem_drop, List.getElem_set]
  split <;> first | omega | rfl

theorem slotRest_wPut (a : BitVec 64) (ws : List (BitVec 64)) {J : Nat} (h16 : J % 16 = 0) (key : BitVec 64)
    (g r : BitVec 32) : SlotRest a (wPut ws (J / 16) key g r) J = SlotRest a ws J := by
  have e2 : 2 * (J / 16) = J / 8 := by omega
  unfold SlotRest wPut
  simp only [e2]
  rw [take_set_ge _ (by omega), take_set_ge _ (by omega), take_set_ge _ (by omega),
    drop_set_lt _ (by omega), drop_set_lt _ (by omega), drop_set_lt _ (by omega)]

/-- **A put folded back**: the three cells after the text's three stores, with the rest, are the area after
`wPut`. -/
theorem slot_join (a : BitVec 64) (ws : List (BitVec 64)) {J : Nat} (h16 : J % 16 = 0)
    (hJ : J / 8 + 1 < ws.length) (key : BitVec 64) (g r : BitVec 32) :
    ((a + BitVec.ofNat 64 J) ↦₆₄ key) ∗
      (((a + BitVec.ofNat 64 J + 8#64) ↦₃₂ g) ∗
        (((a + BitVec.ofNat 64 J + 12#64) ↦₃₂ r) ∗ SlotRest a ws J)) =
      (a ↦₆₄* wPut ws (J / 16) key g r) := by
  have e2 : 2 * (J / 16) = J / 8 := by omega
  have hl : J / 8 + 1 < (wPut ws (J / 16) key g r).length := by rw [length_wPut]; exact hJ
  have hj : 2 * (J / 16) + 1 < ws.length := by omega
  rw [slot_split a _ h16 hl, slotRest_wPut a ws h16, wKey_wPut_same _ _ _ _ _ hj, wGen_wPut_same _ _ _ _ _ hj,
    wRes_wPut_same _ _ _ _ _ hj]

end ConLecheX86.Prove.F11
