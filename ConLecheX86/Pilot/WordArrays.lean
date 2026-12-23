import X86WP.Heap.Extra

open Kraken.X64

open X86WP.Heap SepProp

namespace ConLecheX86.WordArrays

theorem ofNat_mul8 (i : Nat) : BitVec.ofNat 64 i * 8#64 = BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]

theorem addr_succ (a : BitVec 64) (k : Nat) :
    a + 8#64 + BitVec.ofNat 64 (8 * k) = a + BitVec.ofNat 64 (8 * (k + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (8 * (k + 1))
  rw [BitVec.ofNat_add_ofNat]
  congr 1
  omega

theorem pointsToWords64_append (ptr : BitVec 64) (ws1 ws2 : List (BitVec 64)) :
    (ptr ↦₆₄* (ws1 ++ ws2)) =
      (ptr ↦₆₄* ws1) ∗ ((ptr + BitVec.ofNat 64 (8 * ws1.length)) ↦₆₄* ws2) := by
  induction ws1 generalizing ptr with
  | nil => simp [pointsToWords64_nil, emp_sepConj]
  | cons w ws1 ih =>
    simp only [List.cons_append, pointsToWords64_cons, List.length_cons, ih (ptr + 8#64), sepConj_assoc]
    rw [addr_succ]

theorem pointsToWords64RO_append (ptr : BitVec 64) (ws1 ws2 : List (BitVec 64)) :
    (ptr ↦₆₄ᵣ* (ws1 ++ ws2)) =
      (ptr ↦₆₄ᵣ* ws1) ∗ ((ptr + BitVec.ofNat 64 (8 * ws1.length)) ↦₆₄ᵣ* ws2) := by
  induction ws1 generalizing ptr with
  | nil => simp [pointsToWords64RO_nil, emp_sepConj]
  | cons w ws1 ih =>
    simp only [List.cons_append, pointsToWords64RO_cons, List.length_cons, ih (ptr + 8#64), sepConj_assoc]
    rw [addr_succ]

/-- An owned word array around cell `i`. -/
theorem words_split (a : BitVec 64) (ws : List (BitVec 64)) (i : Nat) (hi : i < ws.length) :
    (a ↦₆₄* ws) =
      (a ↦₆₄* ws.take i) ∗ ((a + BitVec.ofNat 64 i * 8#64) ↦₆₄ ws.getD i 0#64) ∗
        ((a + BitVec.ofNat 64 i * 8#64 + 8#64) ↦₆₄* ws.drop (i + 1)) := by
  conv => lhs; rw [← List.take_append_drop i ws]
  rw [pointsToWords64_append, List.drop_eq_getElem_cons hi, pointsToWords64_cons, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt hi), ofNat_mul8, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some]

/-- A read-only word array around cell `i`. -/
theorem wordsRO_split (a : BitVec 64) (ws : List (BitVec 64)) (i : Nat) (hi : i < ws.length) :
    (a ↦₆₄ᵣ* ws) =
      (a ↦₆₄ᵣ* ws.take i) ∗ ((a + BitVec.ofNat 64 i * 8#64) ↦₆₄ᵣ ws.getD i 0#64) ∗
        ((a + BitVec.ofNat 64 i * 8#64 + 8#64) ↦₆₄ᵣ* ws.drop (i + 1)) := by
  conv => lhs; rw [← List.take_append_drop i ws]
  rw [pointsToWords64RO_append, List.drop_eq_getElem_cons hi, pointsToWords64RO_cons, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt hi), ofNat_mul8, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some]

/-- After a store of `v` into cell `i`: the split form folds back to `ws.set i v`. -/
theorem words_set (a : BitVec 64) (ws : List (BitVec 64)) (i : Nat) (hi : i < ws.length) (v : BitVec 64) :
    (a ↦₆₄* ws.take i) ∗ ((a + BitVec.ofNat 64 i * 8#64) ↦₆₄ v) ∗
        ((a + BitVec.ofNat 64 i * 8#64 + 8#64) ↦₆₄* ws.drop (i + 1)) =
      (a ↦₆₄* ws.set i v) := by
  have hi' : i < (ws.set i v).length := by rw [List.length_set]; exact hi
  rw [words_split a (ws.set i v) i hi', List.take_set_of_le (Nat.le_refl i),
    List.drop_set_of_lt (Nat.lt_succ_self i), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
    Option.getD_some, List.getElem_set_self]

end ConLecheX86.WordArrays

namespace ConLecheX86.WordArrays

/-- An owned word array around cell `j`, a machine word, with the cell's address `a + j * 8`. -/
theorem words_splitB (a j : BitVec 64) (ws : List (BitVec 64)) (hj : j.toNat < ws.length) :
    (a ↦₆₄* ws) =
      (a ↦₆₄* ws.take j.toNat) ∗ ((a + j * 8#64) ↦₆₄ ws.getD j.toNat 0#64) ∗
        ((a + j * 8#64 + 8#64) ↦₆₄* ws.drop (j.toNat + 1)) := by
  have e : BitVec.ofNat 64 j.toNat = j := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have := words_split a ws j.toNat hj
  rw [e] at this; exact this

/-- A read-only word array around cell `j`, a machine word. -/
theorem wordsRO_splitB (a j : BitVec 64) (ws : List (BitVec 64)) (hj : j.toNat < ws.length) :
    (a ↦₆₄ᵣ* ws) =
      (a ↦₆₄ᵣ* ws.take j.toNat) ∗ ((a + j * 8#64) ↦₆₄ᵣ ws.getD j.toNat 0#64) ∗
        ((a + j * 8#64 + 8#64) ↦₆₄ᵣ* ws.drop (j.toNat + 1)) := by
  have e : BitVec.ofNat 64 j.toNat = j := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have := wordsRO_split a ws j.toNat hj
  rw [e] at this; exact this

end ConLecheX86.WordArrays
