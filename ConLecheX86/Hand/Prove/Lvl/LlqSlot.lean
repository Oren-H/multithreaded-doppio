import X86WP.Heap.Store
import X86WP.Heap.Field

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.Hand.Prove.Lvl.LlqSlot

/-- The four words of `q` from word `j`. -/
def slot4 (q : List (BitVec 64)) (j : Nat) : List (BitVec 64) :=
  [q.getD j 0#64, q.getD (j + 1) 0#64, q.getD (j + 2) 0#64, q.getD (j + 3) 0#64]

/-- Word 0 of the slot list. -/
theorem slot4_get0 (q : List (BitVec 64)) (j : Nat) : (slot4 q j).getD 0 0#64 = q.getD j 0#64 := rfl

/-- Word 1 of the slot list. -/
theorem slot4_get1 (q : List (BitVec 64)) (j : Nat) : (slot4 q j).getD 1 0#64 = q.getD (j + 1) 0#64 := rfl

/-- Word 2 of the slot list. -/
theorem slot4_get2 (q : List (BitVec 64)) (j : Nat) : (slot4 q j).getD 2 0#64 = q.getD (j + 2) 0#64 := rfl

def join4 (q : List (BitVec 64)) (j : Nat) (L : List (BitVec 64)) : List (BitVec 64) :=
  q.take j ++ (L ++ q.drop (j + 4))

theorem drop_slot4 {q : List (BitVec 64)} {j : Nat} (h : j + 4 ≤ q.length) :
    q.drop j = slot4 q j ++ q.drop (j + 4) := by
  rw [List.drop_eq_getElem_cons (by omega : j < q.length),
    List.drop_eq_getElem_cons (by omega : j + 1 < q.length),
    List.drop_eq_getElem_cons (by omega : j + 1 + 1 < q.length),
    List.drop_eq_getElem_cons (by omega : j + 1 + 1 + 1 < q.length)]
  simp only [slot4, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < q.length),
    List.getElem?_eq_getElem (by omega : j + 1 < q.length), List.getElem?_eq_getElem (by omega : j + 2 < q.length),
    List.getElem?_eq_getElem (by omega : j + 3 < q.length), Option.getD_some, List.cons_append, List.nil_append]

theorem ofNat_eight {O : BitVec 64} (hO : O.toNat % 8 = 0) : BitVec.ofNat 64 (8 * (O.toNat / 8)) = O := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  have := O.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- **The list as the slot at `A = a + O` and the words around it.** -/
theorem slot_split (a O A : BitVec 64) (q : List (BitVec 64)) (hA : A = a + O) (hO : O.toNat % 8 = 0)
    (hlt : O.toNat / 8 + 4 ≤ q.length) :
    (a ↦₆₄* q) = (A ↦₆₄* slot4 q (O.toNat / 8)) ∗
      ((a ↦₆₄* q.take (O.toNat / 8)) ∗ ((A + 32#64) ↦₆₄* q.drop (O.toNat / 8 + 4))) := by
  conv => lhs; rw [← List.take_append_drop (O.toNat / 8) q, drop_slot4 hlt]
  rw [WordList.words_append, WordList.words_append, List.length_take, Nat.min_eq_left (by omega),
    ofNat_eight hO, ← hA, sepConj_left_comm]
  rfl

/-- **A slot of four words put back.** -/
theorem slot_join (a O A : BitVec 64) (q L : List (BitVec 64)) (hA : A = a + O) (hO : O.toNat % 8 = 0)
    (hlt : O.toNat / 8 + 4 ≤ q.length) (hL : L.length = 4) :
    (A ↦₆₄* L) ∗ ((a ↦₆₄* q.take (O.toNat / 8)) ∗ ((A + 32#64) ↦₆₄* q.drop (O.toNat / 8 + 4))) =
      (a ↦₆₄* join4 q (O.toNat / 8) L) := by
  rw [join4, WordList.words_append, WordList.words_append, List.length_take, Nat.min_eq_left (by omega),
    ofNat_eight hO, ← hA, hL, sepConj_left_comm]

theorem join4_length {q L : List (BitVec 64)} {j : Nat} (hlt : j + 4 ≤ q.length) (hL : L.length = 4) :
    (join4 q j L).length = q.length := by
  simp only [join4, List.length_append, List.length_take, List.length_drop, hL]
  omega

/-- A word outside the slot is the list's. -/
theorem getD_join_out {q L : List (BitVec 64)} {j k : Nat} (hlt : j + 4 ≤ q.length) (hL : L.length = 4)
    (hk : k < j ∨ j + 4 ≤ k) : (join4 q j L).getD k 0#64 = q.getD k 0#64 := by
  simp only [join4, List.getD_eq_getElem?_getD]
  rcases hk with hk | hk
  · rw [List.getElem?_append_left (by rw [List.length_take]; omega), List.getElem?_take]
    simp [hk]
  · rw [List.getElem?_append_right (by rw [List.length_take]; omega),
      List.getElem?_append_right (by rw [List.length_take, hL]; omega), List.getElem?_drop, List.length_take,
      hL, Nat.min_eq_left (by omega)]
    congr 2
    omega

/-- A word inside the slot is `L`'s. -/
theorem getD_join_in {q L : List (BitVec 64)} {j k : Nat} (hlt : j + 4 ≤ q.length) (hL : L.length = 4)
    (hk : k < 4) : (join4 q j L).getD (j + k) 0#64 = L.getD k 0#64 := by
  simp only [join4, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [List.length_take]; omega),
    List.getElem?_append_left (by rw [List.length_take, hL]; omega), List.length_take, Nat.min_eq_left (by omega)]
  congr 2
  omega

/-- The slot's first word is `L`'s first. -/
theorem getD_join_at {q L : List (BitVec 64)} {j : Nat} (hlt : j + 4 ≤ q.length) (hL : L.length = 4) :
    (join4 q j L).getD j 0#64 = L.getD 0 0#64 := by
  have h := getD_join_in (k := 0) hlt hL (by decide)
  rw [Nat.add_zero] at h
  exact h

theorem slot_written (Q : List (BitVec 64)) (J : Nat) (a b : BitVec 64) (c d : BitVec 32) :
    (((slot4 Q J).set 0 a).set 1 b).set 2
        (putW (((((slot4 Q J).set 0 a).set 1 b).set 2
          (putW ((((slot4 Q J).set 0 a).set 1 b).getD 2 0#64) 0 .W32 c)).getD 2 0#64) 4 .W32 d) =
      [a, b, putW (putW (Q.getD (J + 2) 0#64) 0 .W32 c) 4 .W32 d, Q.getD (J + 3) 0#64] := rfl

theorem putW2_toNat (X : BitVec 64) (c d : BitVec 32) :
    (putW (putW X 0 .W32 c) 4 .W32 d).toNat = c.toNat + d.toNat * 2 ^ 32 := by
  rw [toNat_putW _ _ .W32 d (by decide), toNat_putW _ _ .W32 c (by decide)]
  have hc := c.isLt
  have hd := d.isLt
  have hX := X.isLt
  simp only [Width.bytes]
  have hY := (putW X 0 .W32 c).isLt
  rw [toNat_putW _ _ .W32 c (by decide)] at hY
  simp only [Width.bytes] at hY
  omega

/-- The low half of the written word 2: `c`. -/
theorem putW2_lo (X : BitVec 64) (c d : BitVec 32) :
    (BitVec.setWidth 32 (putW (putW X 0 .W32 c) 4 .W32 d)).toNat = c.toNat := by
  rw [BitVec.toNat_setWidth, putW2_toNat]
  have hc := c.isLt
  omega

/-- The high half of the written word 2: `d`. -/
theorem putW2_hi (X : BitVec 64) (c d : BitVec 32) :
    (BitVec.setWidth 32 (putW (putW X 0 .W32 c) 4 .W32 d >>> 32)).toNat = d.toNat := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, putW2_toNat, Nat.shiftRight_eq_div_pow]
  have hc := c.isLt
  have hd := d.isLt
  omega

/-- The key word `r << 32 | l` of two 32-bit halves. -/
theorem key_toNat (r l : BitVec 64) :
    ((BitVec.setWidth 64 (BitVec.setWidth 32 r) <<< 32) ||| BitVec.setWidth 64 (BitVec.setWidth 32 l)).toNat =
      l.toNat % 2 ^ 32 + r.toNat % 2 ^ 32 * 2 ^ 32 := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth]
  have hl : l.toNat % 2 ^ 32 % 2 ^ 64 = l.toNat % 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
  have hr : r.toNat % 2 ^ 32 % 2 ^ 64 = r.toNat % 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
  rw [hl, hr, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), mul_two_pow_lor _ (Nat.mod_lt _ (by decide))]

/-- The low half of the key word: `l`. -/
theorem key_lo (r l : BitVec 64) :
    (BitVec.setWidth 32 ((BitVec.setWidth 64 (BitVec.setWidth 32 r) <<< 32) |||
      BitVec.setWidth 64 (BitVec.setWidth 32 l))).toNat = l.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_setWidth, key_toNat]
  omega

/-- The high half of the key word: `r`. -/
theorem key_hi (r l : BitVec 64) :
    (BitVec.setWidth 32 (((BitVec.setWidth 64 (BitVec.setWidth 32 r) <<< 32) |||
      BitVec.setWidth 64 (BitVec.setWidth 32 l)) >>> 32)).toNat = r.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, key_toNat, Nat.shiftRight_eq_div_pow]
  omega

end ConLecheX86.Hand.Prove.Lvl.LlqSlot
