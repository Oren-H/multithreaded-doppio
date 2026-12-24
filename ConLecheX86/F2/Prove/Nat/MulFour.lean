import ConLecheX86.Prove.Nat.Mul

open Kraken.X64

open X86WP.Heap

namespace ConLecheX86.F2.Prove.Nat.Mul

open ConLecheX86.Prove.Nat
open ConLecheX86.Prove.Nat.Mul (colLoop rowLoop colStep outW carry outW_succ carry_succ colLoop_length rowLoop_length
  colLoop_getD_of_ge words_cell getD_append_left)

/-! ## The arrays -/

theorem drop_getD {ws : List (BitVec 64)} {n : Nat} (h : n < ws.length) : ws.drop n = ws.getD n 0#64 :: ws.drop (n + 1) := by
  rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- A read-only word array around the four cells from `j` on, `j` a machine word. -/
theorem wordsRO_four (a j : BitVec 64) (ws : List (BitVec 64)) (hj : j.toNat + 4 ≤ ws.length) :
    (a ↦₆₄ᵣ* ws) =
      (a ↦₆₄ᵣ* ws.take j.toNat) ∗ ((a + j * 8#64) ↦₆₄ᵣ ws.getD j.toNat 0#64) ∗ ((a + j * 8#64 + 8#64) ↦₆₄ᵣ ws.getD (j.toNat + 1) 0#64) ∗
        ((a + j * 8#64 + 16#64) ↦₆₄ᵣ ws.getD (j.toNat + 2) 0#64) ∗ ((a + j * 8#64 + 24#64) ↦₆₄ᵣ ws.getD (j.toNat + 3) 0#64) ∗
        ((a + j * 8#64 + 32#64) ↦₆₄ᵣ* ws.drop (j.toNat + 4)) := by
  rw [ConLecheX86.WordArrays.wordsRO_splitB a j ws (by omega), drop_getD (n := j.toNat + 1) (by omega), drop_getD (n := j.toNat + 1 + 1) (by omega),
    drop_getD (n := j.toNat + 1 + 1 + 1) (by omega), pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_cons]
  generalize a + j * 8#64 = p
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl, show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    show p + 24#64 + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl]

/-- An owned word array around the four cells from `i + j` on, the first at `q + j * 8` where `q = p + 8 i`. -/
theorem words_four (p q j : BitVec 64) (ws : List (BitVec 64)) (i : Nat) (hq : q = p + BitVec.ofNat 64 (8 * i)) (hj : i + j.toNat + 4 ≤ ws.length) :
    (p ↦₆₄* ws) =
      (p ↦₆₄* ws.take (i + j.toNat)) ∗ ((q + j * 8#64) ↦₆₄ ws.getD (i + j.toNat) 0#64) ∗ ((q + j * 8#64 + 8#64) ↦₆₄ ws.getD (i + j.toNat + 1) 0#64) ∗
        ((q + j * 8#64 + 16#64) ↦₆₄ ws.getD (i + j.toNat + 2) 0#64) ∗ ((q + j * 8#64 + 24#64) ↦₆₄ ws.getD (i + j.toNat + 3) 0#64) ∗
        ((q + j * 8#64 + 32#64) ↦₆₄* ws.drop (i + j.toNat + 4)) := by
  rw [words_cell p q j ws i hq (by omega), drop_getD (n := i + j.toNat + 1) (by omega), drop_getD (n := i + j.toNat + 1 + 1) (by omega),
    drop_getD (n := i + j.toNat + 1 + 1 + 1) (by omega), pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons]
  generalize q + j * 8#64 = p
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl, show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    show p + 24#64 + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl]

/-- Four words set, from place `n` on. -/
def set4 (ws : List (BitVec 64)) (n : Nat) (v0 v1 v2 v3 : BitVec 64) : List (BitVec 64) :=
  (((ws.set n v0).set (n + 1) v1).set (n + 2) v2).set (n + 3) v3

/-- The four cells with new words fold back to the array with these words set. -/
theorem words_four_set (p q j : BitVec 64) (ws : List (BitVec 64)) (i : Nat) (hq : q = p + BitVec.ofNat 64 (8 * i)) (hj : i + j.toNat + 4 ≤ ws.length)
    (v0 v1 v2 v3 : BitVec 64) :
    (p ↦₆₄* ws.take (i + j.toNat)) ∗ ((q + j * 8#64) ↦₆₄ v0) ∗ ((q + j * 8#64 + 8#64) ↦₆₄ v1) ∗ ((q + j * 8#64 + 16#64) ↦₆₄ v2) ∗
        ((q + j * 8#64 + 24#64) ↦₆₄ v3) ∗ ((q + j * 8#64 + 32#64) ↦₆₄* ws.drop (i + j.toNat + 4)) =
      (p ↦₆₄* set4 ws (i + j.toNat) v0 v1 v2 v3) := by
  have hl : (set4 ws (i + j.toNat) v0 v1 v2 v3).length = ws.length := by simp only [set4, List.length_set]
  rw [words_four p q j (set4 ws (i + j.toNat) v0 v1 v2 v3) i hq (by rw [hl]; exact hj)]
  generalize i + j.toNat = n at hj hl ⊢
  have ht : (set4 ws n v0 v1 v2 v3).take n = ws.take n := by
    simp only [set4]
    rw [List.take_set_of_le (by omega), List.take_set_of_le (by omega), List.take_set_of_le (by omega), List.take_set_of_le (by omega)]
  have hd : (set4 ws n v0 v1 v2 v3).drop (n + 4) = ws.drop (n + 4) := by
    simp only [set4]
    rw [List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega)]
  have g0 : (set4 ws n v0 v1 v2 v3).getD n 0#64 = v0 := by
    simp only [set4, List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]; rfl
  have g1 : (set4 ws n v0 v1 v2 v3).getD (n + 1) 0#64 = v1 := by
    simp only [set4, List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp only [List.length_set]; omega)]; rfl
  have g2 : (set4 ws n v0 v1 v2 v3).getD (n + 2) 0#64 = v2 := by
    simp only [set4, List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp only [List.length_set]; omega)]; rfl
  have g3 : (set4 ws n v0 v1 v2 v3).getD (n + 3) 0#64 = v3 := by
    simp only [set4, List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_self (by simp only [List.length_set]; omega)]; rfl
  rw [ht, hd, g0, g1, g2, g3]

/-! ## The lists -/

theorem outW_getD (y : MulArgs) (i j c : Nat) (T : List (BitVec 64)) (h : i + j + c < y.a.length + y.b.length) :
    (outW y i (j + c)).getD (i + (j + c)) 0#64 = (outW y i j ++ T).getD (i + j + c) 0#64 := by
  have hl : (outW y i j).length = y.a.length + y.b.length := by simp only [outW, colLoop_length, rowLoop_length]
  rw [getD_append_left _ _ (by omega)]
  simp only [outW]
  rw [colLoop_getD_of_ge _ _ _ _ _ _ (by omega), colLoop_getD_of_ge _ _ _ _ _ _ (by omega), Nat.add_assoc]

/-- The number whose two words a column leaves: `b[j + c] * a[i] + k + w`, `w` the out word as the round found it. -/
def colSum (y : MulArgs) (i j c : Nat) (k w : BitVec 64) : Nat := (y.b.getD (j + c) 0#64).toNat * (y.a.getD i 0#64).toNat + k.toNat + w.toNat

/-- The carry behind column `j + c`. -/
theorem carry_four (y : MulArgs) (i j c : Nat) (T : List (BitVec 64)) (h : i + j + c < y.a.length + y.b.length) :
    BitVec.ofNat 64 (colSum y i j c (carry y i (j + c)) ((outW y i j ++ T).getD (i + j + c) 0#64) / 2 ^ 64) = carry y i (j + c + 1) := by
  rw [carry_succ, outW_getD y i j c T h]
  rfl

/-- **A round**: four columns set four words of the out buffer. -/
theorem outW_four (y : MulArgs) (i j : Nat) (T : List (BitVec 64)) (h : i + j + 4 ≤ y.a.length + y.b.length) :
    outW y i (j + 4) ++ T = set4 (outW y i j ++ T) (i + j)
      (BitVec.ofNat 64 (colSum y i j 0 (carry y i j) ((outW y i j ++ T).getD (i + j) 0#64)))
      (BitVec.ofNat 64 (colSum y i j 1 (carry y i (j + 1)) ((outW y i j ++ T).getD (i + j + 1) 0#64)))
      (BitVec.ofNat 64 (colSum y i j 2 (carry y i (j + 2)) ((outW y i j ++ T).getD (i + j + 2) 0#64)))
      (BitVec.ofNat 64 (colSum y i j 3 (carry y i (j + 3)) ((outW y i j ++ T).getD (i + j + 3) 0#64))) := by
  have hl : (outW y i j).length = y.a.length + y.b.length := by simp only [outW, colLoop_length, rowLoop_length]
  have e0 := outW_getD y i j 0 T (by omega)
  have e1 := outW_getD y i j 1 T (by omega)
  have e2 := outW_getD y i j 2 T (by omega)
  have e3 := outW_getD y i j 3 T (by omega)
  simp only [Nat.add_zero] at e0
  rw [show j + 4 = j + 3 + 1 from rfl, outW_succ, e3, outW_succ y i (j + 2), e2, outW_succ y i (j + 1), e1, outW_succ y i j, e0]
  simp only [set4, colSum, Nat.add_zero, ← Nat.add_assoc]
  rw [List.set_append_left _ _ (by omega), List.set_append_left _ _ (by simp only [List.length_set]; omega),
    List.set_append_left _ _ (by simp only [List.length_set]; omega), List.set_append_left _ _ (by simp only [List.length_set]; omega)]

end ConLecheX86.F2.Prove.Nat.Mul
