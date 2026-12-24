import ConLecheX86.F2.Prove.Nat.MulFour
import ConLecheX86.F2.Prove.Nat.ColNew
import ConLecheX86.F2.Prove.Nat.SqrCode
import ConLecheX86.F2.Prove.Nat.SqrMath

open Kraken.X64

open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Nat.Sqr

open ConLecheX86.Prove.Nat ConLecheX86.F2.Prove.Nat ConLecheX86.F2.Prove.Nat.Col
open ConLecheX86.Prove.Nat.Mul (colLoop colStep colLoop_length colLoop_getD_of_ge words_cell words_cell_set wordsRO_cell0
  getD_append_left ult_ofNat addr_of_eq)
open ConLecheX86.F2.Prove.Nat.Mul (drop_getD wordsRO_four words_four words_four_set set4)

/-! ## The arrays -/

/-- An owned word array around the two cells from `i + j` on, the first at `q + j * 8` where `q = p + 8 i`. -/
theorem words_two (p q j : BitVec 64) (ws : List (BitVec 64)) (i : Nat) (hq : q = p + BitVec.ofNat 64 (8 * i))
    (hj : i + j.toNat + 2 ≤ ws.length) :
    (p ↦₆₄* ws) =
      (p ↦₆₄* ws.take (i + j.toNat)) ∗ ((q + j * 8#64) ↦₆₄ ws.getD (i + j.toNat) 0#64) ∗
        ((q + j * 8#64 + 8#64) ↦₆₄ ws.getD (i + j.toNat + 1) 0#64) ∗
        ((q + j * 8#64 + 16#64) ↦₆₄* ws.drop (i + j.toNat + 2)) := by
  rw [words_cell p q j ws i hq (by omega), drop_getD (n := i + j.toNat + 1) (by omega), pointsToWords64_cons]
  generalize q + j * 8#64 = p
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl]

/-- The two cells with new words fold back to the array with these words set. -/
theorem words_two_set (p q j : BitVec 64) (ws : List (BitVec 64)) (i : Nat) (hq : q = p + BitVec.ofNat 64 (8 * i))
    (hj : i + j.toNat + 2 ≤ ws.length) (v0 v1 : BitVec 64) :
    (p ↦₆₄* ws.take (i + j.toNat)) ∗ ((q + j * 8#64) ↦₆₄ v0) ∗ ((q + j * 8#64 + 8#64) ↦₆₄ v1) ∗
        ((q + j * 8#64 + 16#64) ↦₆₄* ws.drop (i + j.toNat + 2)) =
      (p ↦₆₄* (ws.set (i + j.toNat) v0).set (i + j.toNat + 1) v1) := by
  rw [words_two p q j ((ws.set (i + j.toNat) v0).set (i + j.toNat + 1) v1) i hq (by simp only [List.length_set]; exact hj)]
  generalize i + j.toNat = n at hj ⊢
  rw [List.take_set_of_le (by omega), List.take_set_of_le (by omega), List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega),
    getD_set_ne (by omega), getD_set_self (by omega), getD_set_self (by rw [List.length_set]; omega)]

/-- The number `a`, read only, around the row's word `i` and the word of its column `j`. -/
theorem ro_one (p q j : BitVec 64) (a : List (BitVec 64)) (i : Nat) (hq : q = p + BitVec.ofNat 64 (8 * i)) (hi : i < a.length)
    (hj : j.toNat < (a.drop (i + 1)).length) :
    (p ↦₆₄ᵣ* a) =
      (p ↦₆₄ᵣ* a.take i) ∗ (q ↦₆₄ᵣ a.getD i 0#64) ∗ ((q + 8#64) ↦₆₄ᵣ* (a.drop (i + 1)).take j.toNat) ∗
        ((q + j * 8#64 + 8#64) ↦₆₄ᵣ (a.drop (i + 1)).getD j.toNat 0#64) ∗
        ((q + j * 8#64 + 16#64) ↦₆₄ᵣ* (a.drop (i + 1)).drop (j.toNat + 1)) := by
  rw [wordsRO_cell0 p q a i hq hi, ConLecheX86.WordArrays.wordsRO_splitB (q + 8#64) j (a.drop (i + 1)) hj]
  rw [show q + 8#64 + j * 8#64 = q + j * 8#64 + 8#64 by ac_rfl,
    show q + j * 8#64 + 8#64 + 8#64 = q + j * 8#64 + 16#64 by rw [BitVec.add_assoc]; rfl]

/-- The number `a`, read only, around the row's word `i` and the words of its four columns from `j` on. -/
theorem ro_four (p q j : BitVec 64) (a : List (BitVec 64)) (i : Nat) (hq : q = p + BitVec.ofNat 64 (8 * i)) (hi : i < a.length)
    (hj : j.toNat + 4 ≤ (a.drop (i + 1)).length) :
    (p ↦₆₄ᵣ* a) =
      (p ↦₆₄ᵣ* a.take i) ∗ (q ↦₆₄ᵣ a.getD i 0#64) ∗ ((q + 8#64) ↦₆₄ᵣ* (a.drop (i + 1)).take j.toNat) ∗
        ((q + j * 8#64 + 8#64) ↦₆₄ᵣ (a.drop (i + 1)).getD j.toNat 0#64) ∗
        ((q + j * 8#64 + 16#64) ↦₆₄ᵣ (a.drop (i + 1)).getD (j.toNat + 1) 0#64) ∗
        ((q + j * 8#64 + 24#64) ↦₆₄ᵣ (a.drop (i + 1)).getD (j.toNat + 2) 0#64) ∗
        ((q + j * 8#64 + 32#64) ↦₆₄ᵣ (a.drop (i + 1)).getD (j.toNat + 3) 0#64) ∗
        ((q + j * 8#64 + 40#64) ↦₆₄ᵣ* (a.drop (i + 1)).drop (j.toNat + 4)) := by
  rw [wordsRO_cell0 p q a i hq hi, wordsRO_four (q + 8#64) j (a.drop (i + 1)) hj]
  rw [show q + 8#64 + j * 8#64 = q + j * 8#64 + 8#64 by ac_rfl]
  generalize q + j * 8#64 = r
  rw [show r + 8#64 + 8#64 = r + 16#64 by rw [BitVec.add_assoc]; rfl, show r + 8#64 + 16#64 = r + 24#64 by rw [BitVec.add_assoc]; rfl,
    show r + 8#64 + 24#64 = r + 32#64 by rw [BitVec.add_assoc]; rfl, show r + 8#64 + 32#64 = r + 40#64 by rw [BitVec.add_assoc]; rfl]

/-- Two more words of the cleared prefix. -/
theorem zeros_two (k : Nat) (o : List (BitVec 64)) (hk : k + 2 ≤ o.length) :
    ((List.replicate k 0#64 ++ o.drop k).set k 0#64).set (k + 1) 0#64 = List.replicate (k + 2) 0#64 ++ o.drop (k + 2) := by
  apply List.ext_getElem?
  intro p
  simp only [List.getElem?_set, List.getElem?_append, List.length_set, List.length_append, List.length_replicate,
    List.length_drop, List.getElem?_replicate, List.getElem?_drop]
  grind

/-! ## Four columns at once -/

/-- The out word of column `j + c` as the row's loop finds it: the `c` columns before it wrote below it. -/
theorem col_getD (ai : BitVec 64) (b : List (BitVec 64)) (i : Nat) (W : List (BitVec 64)) (j c : Nat) (T : List (BitVec 64))
    (h : i + j + c < W.length) :
    (colLoop ai b i W (j + c)).1.getD (i + (j + c)) 0#64 = ((colLoop ai b i W j).1 ++ T).getD (i + j + c) 0#64 := by
  have hl := colLoop_length ai b i W j
  rw [getD_append_left _ _ (by omega), colLoop_getD_of_ge _ _ _ _ _ _ (by omega), colLoop_getD_of_ge _ _ _ _ _ _ (by omega),
    Nat.add_assoc]

/-- The number whose two words a column leaves. -/
def colSum (ai : BitVec 64) (b : List (BitVec 64)) (n : Nat) (k w : BitVec 64) : Nat :=
  (b.getD n 0#64).toNat * ai.toNat + k.toNat + w.toNat

/-- The carry behind column `j + c`, from the out word as the round found it. -/
theorem col_carry (ai : BitVec 64) (b : List (BitVec 64)) (i : Nat) (W : List (BitVec 64)) (j c : Nat) (T : List (BitVec 64))
    (h : i + j + c < W.length) :
    BitVec.ofNat 64 (colSum ai b (j + c) (colLoop ai b i W (j + c)).2 (((colLoop ai b i W j).1 ++ T).getD (i + j + c) 0#64) / 2 ^ 64) =
      (colLoop ai b i W (j + c + 1)).2 := by
  rw [← col_getD ai b i W j c T h]
  rfl

theorem col_out (ai : BitVec 64) (b : List (BitVec 64)) (i : Nat) (W : List (BitVec 64)) (j : Nat) (T : List (BitVec 64))
    (h : i + j < W.length) :
    (colLoop ai b i W (j + 1)).1 ++ T = ((colLoop ai b i W j).1 ++ T).set (i + j)
      (BitVec.ofNat 64 (colSum ai b j (colLoop ai b i W j).2 (((colLoop ai b i W j).1 ++ T).getD (i + j) 0#64))) := by
  have hl := colLoop_length ai b i W j
  rw [getD_append_left _ _ (by omega), List.set_append_left _ _ (by omega)]
  rfl

/-- **A round**: four columns set four words of the out buffer. -/
theorem col_out_four (ai : BitVec 64) (b : List (BitVec 64)) (i : Nat) (W : List (BitVec 64)) (j : Nat) (T : List (BitVec 64))
    (h : i + j + 4 ≤ W.length) :
    (colLoop ai b i W (j + 4)).1 ++ T = set4 ((colLoop ai b i W j).1 ++ T) (i + j)
      (BitVec.ofNat 64 (colSum ai b j (colLoop ai b i W j).2 (((colLoop ai b i W j).1 ++ T).getD (i + j) 0#64)))
      (BitVec.ofNat 64 (colSum ai b (j + 1) (colLoop ai b i W (j + 1)).2 (((colLoop ai b i W j).1 ++ T).getD (i + j + 1) 0#64)))
      (BitVec.ofNat 64 (colSum ai b (j + 2) (colLoop ai b i W (j + 2)).2 (((colLoop ai b i W j).1 ++ T).getD (i + j + 2) 0#64)))
      (BitVec.ofNat 64 (colSum ai b (j + 3) (colLoop ai b i W (j + 3)).2 (((colLoop ai b i W j).1 ++ T).getD (i + j + 3) 0#64))) := by
  have e1 := col_getD ai b i W j 1 T (by omega)
  have e2 := col_getD ai b i W j 2 T (by omega)
  have e3 := col_getD ai b i W j 3 T (by omega)
  have l1 := colLoop_length ai b i W (j + 1)
  have l2 := colLoop_length ai b i W (j + 2)
  have l3 := colLoop_length ai b i W (j + 3)
  rw [show j + 4 = j + 3 + 1 from rfl, col_out ai b i W (j + 3) T (by omega), getD_append_left _ _ (by omega), e3,
    show j + 3 = j + 2 + 1 from rfl, col_out ai b i W (j + 2) T (by omega), getD_append_left _ _ (by omega), e2,
    show j + 2 = j + 1 + 1 from rfl, col_out ai b i W (j + 1) T (by omega), getD_append_left _ _ (by omega), e1,
    col_out ai b i W j T (by omega)]
  rfl

/-! ## The last loop's round -/

theorem two_out (a X : List (BitVec 64)) (i : Nat) (T : List (BitVec 64)) (h : 2 * i + 2 ≤ X.length) :
    (twoLoop a X (i + 1)).1 ++ T =
      (((twoLoop a X i).1 ++ T).set (2 * i) (BitVec.ofNat 64 (twoSum (a.getD i 0#64) (((twoLoop a X i).1 ++ T).getD (2 * i) 0#64)
        (((twoLoop a X i).1 ++ T).getD (2 * i + 1) 0#64) (twoLoop a X i).2))).set (2 * i + 1)
      (BitVec.ofNat 64 (twoSum (a.getD i 0#64) (((twoLoop a X i).1 ++ T).getD (2 * i) 0#64)
        (((twoLoop a X i).1 ++ T).getD (2 * i + 1) 0#64) (twoLoop a X i).2 / 2 ^ 64)) := by
  have hl := twoLoop_length a X i
  rw [getD_append_left _ _ (by omega), getD_append_left _ _ (by omega), List.set_append_left _ _ (by omega),
    List.set_append_left _ _ (by rw [List.length_set]; omega)]
  rfl

theorem two_carry (a X : List (BitVec 64)) (i : Nat) (T : List (BitVec 64)) (h : 2 * i + 2 ≤ X.length) :
    (twoLoop a X (i + 1)).2 = BitVec.ofNat 64 (twoSum (a.getD i 0#64) (((twoLoop a X i).1 ++ T).getD (2 * i) 0#64)
      (((twoLoop a X i).1 ++ T).getD (2 * i + 1) 0#64) (twoLoop a X i).2 / 2 ^ 128) := by
  have hl := twoLoop_length a X i
  rw [getD_append_left _ _ (by omega), getD_append_left _ _ (by omega)]
  rfl

/-- A carry as a number. -/
theorem carry_nat (n : Nat) (h : n < 2 ^ 65) : (decide (18446744073709551616 ≤ n)).toNat = n / 2 ^ 64 := by
  by_cases c : 18446744073709551616 ≤ n <;>
    simp only [c, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false] <;> omega

/-- A carry as a word: the third word of a sum below `2^65`. -/
theorem carry_word (n : Nat) (h : n < 2 ^ 65) :
    (BitVec.ofNat 64 (decide (18446744073709551616 ≤ n)).toNat).toNat = n / 2 ^ 64 := by
  by_cases c : 18446744073709551616 ≤ n <;>
    simp only [c, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false, BitVec.toNat_ofNat] <;> omega

theorem hi_word (a b : BitVec 64) :
    (BitVec.ofInt 64 ((a.unsigned * b.unsigned) >>> 64)).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  rw [X86WP.mul_hi_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have ha := a.isLt; have hb := b.isLt
  have := Nat.mul_lt_mul'' ha hb
  exact Nat.div_lt_of_lt_mul this

/-- The carry of `adc`. -/
theorem adc_cf (a b : BitVec 64) (c : Bool) :
    (X86WP.Flags.adc (w := .W64) a b c).cf = decide (18446744073709551616 ≤ a.toNat + b.toNat + c.toNat) := by
  have ha := a.isLt; have hb := b.isLt
  have hc : c.toNat ≤ 1 := Bool.toNat_le c
  simp only [X86WP.Flags.adc, Kraken.X64.StatusFlags.from_result]
  have hs : (a + b + BitVec.ofNat 64 c.toNat).toNat = (a.toNat + b.toNat + c.toNat) % 2 ^ 64 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  by_cases h : 18446744073709551616 ≤ a.toNat + b.toNat + c.toNat
  · rw [decide_eq_true h, bne_iff_ne]
    show ((a + b + BitVec.ofNat 64 c.toNat).toNat : Int) ≠ (a.toNat : Int) + (b.toNat : Int) + (c.toNat : Int)
    omega
  · rw [decide_eq_false h, bne_eq_false_iff_eq]
    show ((a + b + BitVec.ofNat 64 c.toNat).toNat : Int) = (a.toNat : Int) + (b.toNat : Int) + (c.toNat : Int)
    omega

/-- The low word of a round's sum. -/
theorem two_lo (x w0 w1 c : BitVec 64) : c + x * x + (w0 + w0) = BitVec.ofNat 64 (twoSum x w0 w1 c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, twoSum]
  omega

/-- The middle word. -/
theorem two_mid (x w0 w1 c : BitVec 64) (hc : c.toNat ≤ 2) :
    BitVec.ofInt 64 ((x.unsigned * x.unsigned) >>> 64) +
          BitVec.ofNat 64 (decide (18446744073709551616 ≤ c.toNat + (x * x).toNat)).toNat +
        (w1 + w1 + BitVec.ofNat 64 (decide (18446744073709551616 ≤ w0.toNat + w0.toNat)).toNat) +
      BitVec.ofNat 64 (decide (18446744073709551616 ≤ (c + x * x).toNat + (w0 + w0).toNat)).toNat =
    BitVec.ofNat 64 (twoSum x w0 w1 c / 2 ^ 64) := by
  have h0 := w0.isLt; have h1 := w1.isLt; have hxx := (x * x).isLt; have hcx := (c + x * x).isLt; have hww := (w0 + w0).isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, hi_word,
    carry_word _ (by omega), carry_word _ (by omega), carry_word _ (by omega), BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_add, BitVec.toNat_mul, twoSum]
  generalize x.toNat * x.toNat = P
  omega

/-- The third word of a sum of three-word parts, in numbers. -/
theorem third_word (P c w0 w1 : Nat) (hP : P ≤ 2 ^ 128 - 2 ^ 65 + 1) (hc : c ≤ 2) (_ : w0 < 2 ^ 64) (_ : w1 < 2 ^ 64) :
    (w1 + w1 + (w0 + w0) / 2 ^ 64) / 2 ^ 64 +
        ((P / 2 ^ 64 + (c + P % 2 ^ 64) / 2 ^ 64) % 2 ^ 64 + ((w1 + w1) % 2 ^ 64 + (w0 + w0) / 2 ^ 64) % 2 ^ 64 +
          ((c + P % 2 ^ 64) % 2 ^ 64 + (w0 + w0) % 2 ^ 64) / 2 ^ 64) / 2 ^ 64 =
      (2 * (w0 + 2 ^ 64 * w1) + P + c) / 2 ^ 128 := by
  rw [Nat.mod_add_mod (w1 + w1)]
  have d1 := Nat.div_add_mod P (2 ^ 64); have m1 := Nat.mod_lt P (show 2 ^ 64 > 0 by decide)
  have b1 : P / 2 ^ 64 ≤ 2 ^ 64 - 2 := by omega
  generalize P / 2 ^ 64 = hi at *
  generalize P % 2 ^ 64 = q0 at *
  have d2 := Nat.div_add_mod (c + q0) (2 ^ 64); have m2 := Nat.mod_lt (c + q0) (show 2 ^ 64 > 0 by decide)
  generalize (c + q0) / 2 ^ 64 = cL at *
  generalize (c + q0) % 2 ^ 64 = q1 at *
  have d3 := Nat.div_add_mod (w0 + w0) (2 ^ 64); have m3 := Nat.mod_lt (w0 + w0) (show 2 ^ 64 > 0 by decide)
  generalize (w0 + w0) / 2 ^ 64 = cD at *
  generalize (w0 + w0) % 2 ^ 64 = q2 at *
  have d4 := Nat.div_add_mod (w1 + w1 + cD) (2 ^ 64); have m4 := Nat.mod_lt (w1 + w1 + cD) (show 2 ^ 64 > 0 by decide)
  generalize (w1 + w1 + cD) / 2 ^ 64 = cE at *
  generalize (w1 + w1 + cD) % 2 ^ 64 = q3 at *
  have d5 := Nat.div_add_mod (q1 + q2) (2 ^ 64); have m5 := Nat.mod_lt (q1 + q2) (show 2 ^ 64 > 0 by decide)
  generalize (q1 + q2) / 2 ^ 64 = cM at *
  generalize (q1 + q2) % 2 ^ 64 = r0 at *
  rw [Nat.mod_eq_of_lt (show hi + cL < 2 ^ 64 by omega)]
  have d6 := Nat.div_add_mod (hi + cL + q3 + cM) (2 ^ 64); have m6 := Nat.mod_lt (hi + cL + q3 + cM) (show 2 ^ 64 > 0 by decide)
  generalize (hi + cL + q3 + cM) / 2 ^ 64 = cF at *
  generalize (hi + cL + q3 + cM) % 2 ^ 64 = r1 at *
  have hu : 2 * (w0 + 2 ^ 64 * w1) + P + c = 2 ^ 128 * (cE + cF) + (2 ^ 64 * r1 + r0) := by omega
  rw [hu, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (show 2 ^ 64 * r1 + r0 < 2 ^ 128 by omega), Nat.add_zero]

/-- The third word: the two carries of the middle words. -/
theorem two_hi (x w0 w1 c : BitVec 64) (hc : c.toNat ≤ 2) :
    BitVec.ofNat 64 (X86WP.Flags.adc (w := .W64) w1 w1 (decide (18446744073709551616 ≤ w0.toNat + w0.toNat))).cf.toNat +
      BitVec.ofNat 64 (X86WP.Flags.adc (w := .W64) (BitVec.ofInt 64 ((x.unsigned * x.unsigned) >>> 64) +
          BitVec.ofNat 64 (decide (18446744073709551616 ≤ c.toNat + (x * x).toNat)).toNat)
        (w1 + w1 + BitVec.ofNat 64 (decide (18446744073709551616 ≤ w0.toNat + w0.toNat)).toNat)
        (decide (18446744073709551616 ≤ (c + x * x).toNat + (w0 + w0).toNat))).cf.toNat =
    BitVec.ofNat 64 (twoSum x w0 w1 c / 2 ^ 128) := by
  have h0 := w0.isLt; have h1 := w1.isLt; have hxx := (x * x).isLt; have hcx := (c + x * x).isLt; have hww := (w0 + w0).isLt
  have hx := x.isLt
  have hP : x.toNat * x.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  rw [show (2 ^ 64 - 1) * (2 ^ 64 - 1) = 2 ^ 128 - 2 ^ 65 + 1 by decide] at hP
  rw [adc_cf, adc_cf, carry_nat (w0.toNat + w0.toNat) (by omega), carry_nat ((c + x * x).toNat + (w0 + w0).toNat) (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add]
  have e1 : (w0.toNat + w0.toNat) / 2 ^ 64 ≤ 1 := by omega
  have e2 : ((c + x * x).toNat + (w0 + w0).toNat) / 2 ^ 64 ≤ 1 := by omega
  have e3 := (BitVec.ofInt 64 ((x.unsigned * x.unsigned) >>> 64) +
    BitVec.ofNat 64 (decide (18446744073709551616 ≤ c.toNat + (x * x).toNat)).toNat).isLt
  have e4 := (w1 + w1 + BitVec.ofNat 64 ((w0.toNat + w0.toNat) / 2 ^ 64)).isLt
  rw [carry_word _ (by omega), carry_word _ (by omega), BitVec.toNat_ofNat]
  have a1 : (x * x).toNat = x.toNat * x.toNat % 2 ^ 64 := BitVec.toNat_mul x x
  have a2 : (c + x * x).toNat = (c.toNat + (x * x).toNat) % 2 ^ 64 := BitVec.toNat_add _ _
  have a3 : (w0 + w0).toNat = (w0.toNat + w0.toNat) % 2 ^ 64 := BitVec.toNat_add _ _
  have a4 : (w1 + w1).toNat = (w1.toNat + w1.toNat) % 2 ^ 64 := BitVec.toNat_add _ _
  rw [BitVec.toNat_add (BitVec.ofInt 64 _), hi_word, carry_word _ (by omega), BitVec.toNat_add (w1 + w1), BitVec.toNat_ofNat, twoSum]
  rw [a2, a1, a3, a4, Nat.mod_eq_of_lt (show (w0.toNat + w0.toNat) / 2 ^ 64 < 2 ^ 64 by omega),
    third_word _ _ _ _ hP hc h0 h1]

/-! ## The cut table -/

inductive Cut
  | entry | clear | row (i : Nat) | col4 (i : Nat) | col (i : Nat) | next (i : Nat) | squares | two (i : Nat)

variable [XHost]

/-- What holds from the clearing on: the frame, the addresses, the lengths, the two arrays' access. -/
def Common (x : SqArgs) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.r9.toBitVec = x.pa ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 (2 * x.a.length) ∧
  1 ≤ x.a.length ∧ x.a.length < 2 ^ 53 ∧ 2 * x.a.length ≤ x.o.length ∧ x.o.length < 2 ^ 53 ∧
  X86WP.RdOK x.pa (8 * x.a.length) ∧ X86WP.WrOK x.po (8 * x.o.length) ∧ X86WP.RdOK s.regs.rsp.toBitVec 8

def RowRegs (x : SqArgs) (i : Nat) (s : MachineData) : Prop :=
  i + 1 < x.a.length ∧ s.regs.rdi.toBitVec = x.pa + BitVec.ofNat 64 (8 * i) ∧
  s.regs.r8.toBitVec = x.po + BitVec.ofNat 64 (8 * (2 * i + 1)) ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 (x.a.length - 1 - i)

abbrev outS (x : SqArgs) (i j : Nat) : List (BitVec 64) := (sqRow x.a i (sqRows x.a i) j).1
abbrev carryS (x : SqArgs) (i j : Nat) : BitVec 64 := (sqRow x.a i (sqRows x.a i) j).2

/-- The words behind the rows, and the last loop over them. -/
abbrev outT (x : SqArgs) (i : Nat) : List (BitVec 64) := (twoLoop x.a (sqRows x.a (x.a.length - 1)) i).1
abbrev carryT (x : SqArgs) (i : Nat) : BitVec 64 := (twoLoop x.a (sqRows x.a (x.a.length - 1)) i).2

omit [XHost] in
theorem outT_succ (x : SqArgs) (i : Nat) (hi : i < x.a.length) (T : List (BitVec 64)) :
    outT x (i + 1) ++ T =
      ((outT x i ++ T).set (2 * i) (BitVec.ofNat 64 (twoSum (x.a.getD i 0#64) ((outT x i ++ T).getD (2 * i) 0#64)
        ((outT x i ++ T).getD (2 * i + 1) 0#64) (carryT x i)))).set (2 * i + 1)
      (BitVec.ofNat 64 (twoSum (x.a.getD i 0#64) ((outT x i ++ T).getD (2 * i) 0#64)
        ((outT x i ++ T).getD (2 * i + 1) 0#64) (carryT x i) / 2 ^ 64)) :=
  two_out x.a _ i T (by rw [sqRows_length]; omega)

omit [XHost] in
theorem carryT_succ (x : SqArgs) (i : Nat) (hi : i < x.a.length) (T : List (BitVec 64)) :
    carryT x (i + 1) = BitVec.ofNat 64 (twoSum (x.a.getD i 0#64) ((outT x i ++ T).getD (2 * i) 0#64)
      ((outT x i ++ T).getD (2 * i + 1) 0#64) (carryT x i) / 2 ^ 128) :=
  two_carry x.a _ i T (by rw [sqRows_length]; omega)

/-- The memory at every cut: the return cell, the number, the out buffer `o'`. -/
def Mem (x : SqArgs) (R : SepProp) (ra : Int64) (s : MachineData) (o' : List (BitVec 64)) : SepProp :=
  (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.po ↦₆₄* o')) ∗ R)

def cuts (x : SqArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "nat_sqr" | .clear => "nat_sqr__clear" | .row _ => "nat_sqr__row" | .col4 _ => "nat_sqr__col4"
    | .col _ => "nat_sqr__col" | .next _ => "nat_sqr__next" | .squares => "nat_sqr__squares" | .two _ => "nat_sqr__two"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        natSqrC.args x s ∧ natSqrC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .clear => fun s => Common x t s ∧ s.regs.rdi.toBitVec = x.pa ∧ s.regs.r8.toBitVec = x.po ∧
        s.regs.rcx.toBitVec = BitVec.ofNat 64 x.a.length ∧
        s.regs.r10.toBitVec.toNat + 2 ≤ 2 * x.a.length ∧ s.regs.r10.toBitVec.toNat % 2 = 0
    | .row i => fun s => Common x t s ∧ RowRegs x i s
    | .col4 i => fun s => Common x t s ∧ RowRegs x i s ∧ s.regs.r10.toBitVec.toNat + 4 ≤ x.a.length - 1 - i ∧
        s.regs.r11.toBitVec = carryS x i s.regs.r10.toBitVec.toNat
    | .col i => fun s => Common x t s ∧ RowRegs x i s ∧ s.regs.r10.toBitVec.toNat ≤ x.a.length - 1 - i ∧
        s.regs.r11.toBitVec = carryS x i s.regs.r10.toBitVec.toNat
    | .next i => fun s => Common x t s ∧ RowRegs x i s
    | .squares => fun s => Common x t s ∧ s.regs.r8.toBitVec = x.po + BitVec.ofNat 64 (8 * (2 * x.a.length - 1))
    | .two i => fun s => Common x t s ∧ s.regs.r8.toBitVec = x.po ∧ i < x.a.length ∧
        s.regs.rdi.toBitVec = BitVec.ofNat 64 (2 * i) ∧ s.regs.r11.toBitVec = carryT x i
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (natSqrC.pre x t.noMem ∗ R))
    | .clear => fun s => SepProp.Satisfies (Mem x R ra s (List.replicate s.regs.r10.toBitVec.toNat 0#64 ++
        x.o.drop s.regs.r10.toBitVec.toNat))
    | .row i => fun s => SepProp.Satisfies (Mem x R ra s (sqRows x.a i ++ x.o.drop (2 * x.a.length)))
    | .col4 i | .col i => fun s => SepProp.Satisfies (Mem x R ra s (outS x i s.regs.r10.toBitVec.toNat ++
        x.o.drop (2 * x.a.length)))
    | .next i => fun s => SepProp.Satisfies (Mem x R ra s (sqRows x.a (i + 1) ++ x.o.drop (2 * x.a.length)))
    | .squares => fun s => SepProp.Satisfies (Mem x R ra s (sqRows x.a (x.a.length - 1) ++ x.o.drop (2 * x.a.length)))
    | .two i => fun s => SepProp.Satisfies (Mem x R ra s (outT x i ++ x.o.drop (2 * x.a.length)))
  meas
    | .entry => fun _ => 2 ^ 120
    | .clear => fun s => 2 ^ 118 + (2 * x.a.length - s.regs.r10.toBitVec.toNat)
    | .row i => fun _ => (x.a.length - i) * 2 ^ 55 + 2 ^ 54 + 2
    | .col4 i | .col i => fun s => (x.a.length - i) * 2 ^ 55 + (x.a.length + 1 - s.regs.r10.toBitVec.toNat)
    | .next i => fun _ => (x.a.length - i) * 2 ^ 55
    | .squares => fun _ => 2 ^ 54
    | .two i => fun _ => x.a.length - i

/-- A return: what the contract's outcome asks, from the result and the memory. -/
theorem sqr_ret {x : SqArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (o' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : SqrResult x st.regs.rax.toBitVec o')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.po ↦₆₄* o')) ∗ R)) :
    natSqrC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [natSqrC_eq]
  refine SepProp.Satisfies.mono ?_ hm
  rw [memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.sepConj_mono (pointsTo64_memRegion _ _) ?_
  refine SepProp.sepConj_mono_left ?_
  exact X86WP.Heap.Entails.sepExists_right o' (SepProp.pure_intro hres)

/-! ## The regions -/

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : SqArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (natSqrC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, hdx, hcx, h1, ha53, ho53⟩, ⟨hra, hwo⟩, hrS⟩ := hpre
  simp only [natSqrC_eq] at hmem
  have hsn : s.regs.rsi.toBitVec.toNat = x.a.length := by rw [hsi, BitVec.toNat_ofNat]; omega
  have hcn : s.regs.rcx.toBitVec.toNat = x.o.length := by rw [hcx, BitVec.toNat_ofNat]; omega
  have hsum : (s.regs.rsi.toBitVec + s.regs.rsi.toBitVec).toNat = 2 * x.a.length := by
    rw [BitVec.toNat_add, hsn]; omega
  have hax : s.regs.rsi.toBitVec + s.regs.rsi.toBitVec = BitVec.ofNat 64 (2 * x.a.length) :=
    BitVec.eq_of_toNat_eq (by rw [hsum, BitVec.toNat_ofNat]; omega)
  xrun hk
  ·
    have hfit : s.regs.rcx.toBitVec.ult (s.regs.rsi.toBitVec + s.regs.rsi.toBitVec) = false := by assumption
    simp only [BitVec.ult, hsum, hcn, decide_eq_false_iff_not] at hfit
    xcut .clear
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hax, h1, ha53, by omega, ho53, hra, hwo, hrS⟩, hdi, hdx, hsi,
        by show (0#64).toNat + 2 ≤ _; simp only [BitVec.toNat_ofNat, Nat.zero_mod]; omega, by first | trivial | rfl⟩
    · show m ⊨ _
      rw [natSqrC_eq] at hm
      simp only [Mem]
      dsimp only at hm
      rw [List.nil_append, List.drop_zero]
      xsep hm
    · show 2 ^ 118 + (2 * x.a.length - (0#64).toNat) < 2 ^ 120
      omega
  ·
    rename_i hfit
    simp only [BitVec.ult, hsum, hcn, decide_eq_true_eq] at hfit
    xend
    rw [hsp, natSqrC_eq] at hm
    exact sqr_ret x.o (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (sqr_result_nofit x hfit) hm

theorem r_clear {k : Nat} (hk : XInfixAt code k) (x : SqArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (natSqrC.Outcome 0 x R ra t) .clear := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hr9, hsi, h1, ha53, hfit, ho53, hra, hwo, hrS⟩, hdi, hr8, hcx, hk2, hev⟩ := hpre
  have hlen : 0 + s.regs.r10.toBitVec.toNat + 2 ≤ (List.replicate s.regs.r10.toBitVec.toNat 0#64 ++
      x.o.drop s.regs.r10.toBitVec.toNat).length := by
    simp only [List.length_append, List.length_replicate, List.length_drop]; omega
  have hq : s.regs.r8.toBitVec = x.po + BitVec.ofNat 64 (8 * 0) := by rw [hr8]; simp
  have hwO : X86WP.WrOK s.regs.r8.toBitVec (8 * x.o.length) := hr8 ▸ hwo
  have hi2 : (s.regs.r10.toBitVec + 2#64).toNat = s.regs.r10.toBitVec.toNat + 2 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hcn : s.regs.rcx.toBitVec.toNat = x.a.length := by rw [hcx, BitVec.toNat_ofNat]; omega
  have hfold := words_two_set x.po s.regs.r8.toBitVec s.regs.r10.toBitVec _ 0 hq hlen 0#64 0#64
  rw [show 0 + s.regs.r10.toBitVec.toNat = s.regs.r10.toBitVec.toNat by omega, zeros_two _ _ (by omega)] at hfold
  simp only [Mem]
  rw [words_two x.po s.regs.r8.toBitVec s.regs.r10.toBitVec _ 0 hq hlen,
    show 0 + s.regs.r10.toBitVec.toNat = s.regs.r10.toBitVec.toNat by omega]
  xrun hk
  ·
    have hlt : (s.regs.r10.toBitVec + 2#64).ult s.regs.rsi.toBitVec = true := by assumption
    rw [hsi, ult_ofNat _ (by omega), hi2] at hlt
    simp only [decide_eq_true_eq] at hlt
    xcut .clear
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hr9, hsi, h1, ha53, hfit, ho53, hra, hwo, hrS⟩, hdi, hr8, hcx,
        by show (s.regs.r10.toBitVec + 2#64).toNat + 2 ≤ _; rw [hi2]; omega,
        by show (s.regs.r10.toBitVec + 2#64).toNat % 2 = 0; rw [hi2]; omega⟩
    · show m ⊨ _
      simp only [Mem]
      rw [hi2, ← hfold]
      xsep hm
    · show 2 ^ 118 + (2 * x.a.length - (s.regs.r10.toBitVec + 2#64).toNat) < _
      rw [hi2]; omega
  ·
    have hge : (s.regs.r10.toBitVec + 2#64).ult s.regs.rsi.toBitVec = false := by assumption
    rw [hsi, ult_ofNat _ (by omega), hi2] at hge
    simp only [decide_eq_false_iff_not] at hge
    have hz : s.regs.rcx.toBitVec - 1#64 = 0#64 := by assumption
    have hn1 : x.a.length = 1 := by
      have := congrArg BitVec.toNat hz
      rw [BitVec.toNat_sub, hcn] at this; simp only [BitVec.toNat_ofNat] at this; omega
    have hk0 : s.regs.r10.toBitVec.toNat + 2 = 2 * x.a.length := by omega
    xcut .squares
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hr9, hsi, h1, ha53, hfit, ho53, hra, hwo, hrS⟩, ?_⟩
      show s.regs.r8.toBitVec + 8#64 = _
      rw [hr8, hn1]
    · show m ⊨ _
      simp only [Mem]
      rw [show x.a.length - 1 = 0 by omega]
      simp only [sqRows]
      rw [← hk0, ← hfold]
      xsep hm
    · show 2 ^ 54 < _
      omega
  ·
    have hge : (s.regs.r10.toBitVec + 2#64).ult s.regs.rsi.toBitVec = false := by assumption
    rw [hsi, ult_ofNat _ (by omega), hi2] at hge
    simp only [decide_eq_false_iff_not] at hge
    have hz : (s.regs.rcx.toBitVec - 1#64 == 0#64) = false := by assumption
    have hn1 : 1 < x.a.length := by
      rcases Nat.lt_or_ge 1 x.a.length with h | h
      · exact h
      · have h' : x.a.length = 1 := by omega
        rw [hcx, h'] at hz
        exact absurd hz (by decide)
    have hk0 : s.regs.r10.toBitVec.toNat + 2 = 2 * x.a.length := by omega
    xcut (.row 0)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hr9, hsi, h1, ha53, hfit, ho53, hra, hwo, hrS⟩, hn1, ?_, ?_, ?_⟩
      · show s.regs.rdi.toBitVec = _; rw [hdi]; simp
      · show s.regs.r8.toBitVec + 8#64 = _; rw [hr8]
      · show s.regs.rcx.toBitVec - 1#64 = _
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, hcn, BitVec.toNat_ofNat]; simp only [BitVec.toNat_ofNat]; omega
    · show m ⊨ _
      simp only [Mem, sqRows]
      rw [← hk0, ← hfold]
      xsep hm
    · show (x.a.length - 0) * 2 ^ 55 + 2 ^ 54 + 2 < _
      omega

theorem r_row {k : Nat} (hk : XInfixAt code k) (x : SqArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) :
    (cuts x R ra t).Region (natSqrC.Outcome 0 x R ra t) (.row i) := by
  xenter hk
  obtain ⟨hC, hi, hdi, hr8, hcx⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hr9, hsi, h1, ha53, hfit, ho53, hra, hwo, hrS⟩ := id hC
  have hrA : X86WP.RdOK s.regs.rdi.toBitVec 8 := by rw [hdi]; exact hra.sub _ _ (by omega)
  simp only [Mem]
  rw [wordsRO_cell0 x.pa s.regs.rdi.toBitVec x.a i hdi (by omega)]
  xrun hk
  ·
    have hz : x.a.getD i 0#64 = 0#64 := by assumption
    xcut (.next i)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hr9, hsi, h1, ha53, hfit, ho53, hra, hwo, hrS⟩, hi, hdi, hr8, hcx⟩
    · show m ⊨ _
      simp only [Mem]
      rw [sqRows_skip x.a i (by omega) hz, wordsRO_cell0 x.pa s.regs.rdi.toBitVec x.a i hdi (by omega)]
      xsep hm
    · show (x.a.length - i) * 2 ^ 55 < (x.a.length - i) * 2 ^ 55 + 2 ^ 54 + 2
      omega
  ·
    xcut (.col i)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hr9, hsi, h1, ha53, hfit, ho53, hra, hwo, hrS⟩, ⟨hi, hdi, hr8, hcx⟩,
        by show (0#64).toNat ≤ _; simp, rfl⟩
    · show m ⊨ _
      simp only [Mem]
      rw [wordsRO_cell0 x.pa s.regs.rdi.toBitVec x.a i hdi (by omega)]
      exact hm
    · show (x.a.length - i) * 2 ^ 55 + (x.a.length + 1 - (0#64).toNat) < (x.a.length - i) * 2 ^ 55 + 2 ^ 54 + 2
      omega
  ·
    have h4 : BitVec.ult s.regs.rcx.toBitVec 4#64 = false := by assumption
    have h4' : 4 ≤ x.a.length - 1 - i := by
      simp only [BitVec.ult, hcx, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h4
      omega
    xcut (.col4 i)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hr9, hsi, h1, ha53, hfit, ho53, hra, hwo, hrS⟩, ⟨hi, hdi, hr8, hcx⟩,
        by show (0#64).toNat + 4 ≤ _; simpa using h4', rfl⟩
    · show m ⊨ _
      simp only [Mem]
      rw [wordsRO_cell0 x.pa s.regs.rdi.toBitVec x.a i hdi (by omega)]
      exact hm
    · show (x.a.length - i) * 2 ^ 55 + (x.a.length + 1 - (0#64).toNat) < (x.a.length - i) * 2 ^ 55 + 2 ^ 54 + 2
      omega

theorem r_next {k : Nat} (hk : XInfixAt code k) (x : SqArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) :
    (cuts x R ra t).Region (natSqrC.Outcome 0 x R ra t) (.next i) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hr9, hsi, h1, ha53, hfit, ho53, hra, hwo, hrS⟩, hi, hdi, hr8, hcx⟩ := hpre
  have hcn : s.regs.rcx.toBitVec.toNat = x.a.length - 1 - i := by rw [hcx, BitVec.toNat_ofNat]; omega
  have hr8' : s.regs.r8.toBitVec + 16#64 = x.po + BitVec.ofNat 64 (8 * (2 * (i + 1) + 1)) := by
    rw [hr8, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
  xrun hk
  ·
    have hz : (s.regs.rcx.toBitVec - 1#64 == 0#64) = false := by assumption
    have hi1 : i + 1 + 1 < x.a.length := by
      have : s.regs.rcx.toBitVec - 1#64 ≠ 0#64 := by simpa using hz
      have h2 : (s.regs.rcx.toBitVec - 1#64).toNat ≠ 0 := fun h => this (BitVec.eq_of_toNat_eq (by simp [h]))
      simp only [BitVec.toNat_sub, hcn, BitVec.toNat_ofNat] at h2; omega
    xcut (.row (i + 1))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hr9, hsi, h1, ha53, hfit, ho53, hra, hwo, hrS⟩, hi1, ?_, hr8', ?_⟩
      · show s.regs.rdi.toBitVec + 8#64 = _
        rw [hdi, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
      · show s.regs.rcx.toBitVec - 1#64 = _
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, hcn, BitVec.toNat_ofNat]; simp only [BitVec.toNat_ofNat]; omega
    · show m ⊨ _
      simp only [Mem] at hm ⊢
      xsep hm
    · show (x.a.length - (i + 1)) * 2 ^ 55 + 2 ^ 54 + 2 < (x.a.length - i) * 2 ^ 55
      omega
  ·
    have hz : s.regs.rcx.toBitVec - 1#64 = 0#64 := by assumption
    have hia : i + 1 = x.a.length - 1 := by
      have := congrArg BitVec.toNat hz
      rw [BitVec.toNat_sub, hcn] at this; simp only [BitVec.toNat_ofNat] at this; omega
    xcut .squares
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hr9, hsi, h1, ha53, hfit, ho53, hra, hwo, hrS⟩, ?_⟩
      show s.regs.r8.toBitVec + 16#64 = _
      rw [hr8', hia]; congr 3; omega
    · show m ⊨ _
      simp only [Mem]
      rw [← hia]
      simp only [Mem] at hm
      xsep hm
    · show 2 ^ 54 < (x.a.length - i) * 2 ^ 55
      omega

theorem r_squares {k : Nat} (hk : XInfixAt code k) (x : SqArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (natSqrC.Outcome 0 x R ra t) .squares := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hr9, hsi, h1, ha53, hfit, ho53, hra, hwo, hrS⟩, hr8⟩ := hpre
  xrun hk
  xcut (.two 0)
  · refine ⟨⟨hsp, hsaved, hdf, hkept, hr9, hsi, h1, ha53, hfit, ho53, hra, hwo, hrS⟩, ?_, h1, by first | trivial | rfl, by first | trivial | rfl⟩
    show s.regs.r8.toBitVec - s.regs.rsi.toBitVec * 8#64 + 8#64 = x.po
    rw [hr8, hsi]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have := x.po.isLt
    omega
  · show m ⊨ _
    simp only [Mem] at hm ⊢
    exact hm
  · show x.a.length - 0 < 2 ^ 54
    omega

theorem r_col {k : Nat} (hk : XInfixAt code k) (x : SqArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) :
    (cuts x R ra t).Region (natSqrC.Outcome 0 x R ra t) (.col i) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hr9, hsi, h1, ha53, hfit, ho53, hra, hwo, hrS⟩, ⟨hi, hdi, hr8, hcx⟩, hj, hr11⟩ := hpre
  have hn64 : x.a.length - 1 - i < 2 ^ 64 := by omega
  have hcn : s.regs.rcx.toBitVec.toNat = x.a.length - 1 - i := by rw [hcx, BitVec.toNat_ofNat]; omega
  have hWl : (outS x i s.regs.r10.toBitVec.toNat).length = 2 * x.a.length := by
    simp only [outS, colLoop_length, sqRows_length]
  have hlb : (x.a.drop (i + 1)).length = x.a.length - 1 - i := by rw [List.length_drop]; omega
  have hrA : X86WP.RdOK s.regs.rdi.toBitVec (8 * (x.a.length - i)) := by rw [hdi]; exact hra.sub _ _ (by omega)
  have hwO : X86WP.WrOK s.regs.r8.toBitVec (8 * (x.o.length - (2 * i + 1))) := by rw [hr8]; exact hwo.sub _ _ (by omega)
  simp only [Mem]
  xrun hk
  ·
    rename_i hlt
    rw [hcx, ult_ofNat _ hn64] at hlt
    simp only [decide_eq_true_eq] at hlt
    have hlen : 2 * i + 1 + s.regs.r10.toBitVec.toNat <
        (outS x i s.regs.r10.toBitVec.toNat ++ x.o.drop (2 * x.a.length)).length := by
      rw [List.length_append, hWl]; omega
    have hj1 : (s.regs.r10.toBitVec + 1#64).toNat = s.regs.r10.toBitVec.toNat + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hc0 := col_carry (x.a.getD i 0#64) (x.a.drop (i + 1)) (2 * i + 1) (sqRows x.a i) s.regs.r10.toBitVec.toNat 0
      (x.o.drop (2 * x.a.length)) (by rw [sqRows_length]; omega)
    have ho1 := col_out (x.a.getD i 0#64) (x.a.drop (i + 1)) (2 * i + 1) (sqRows x.a i) s.regs.r10.toBitVec.toNat
      (x.o.drop (2 * x.a.length)) (by rw [sqRows_length]; omega)
    simp only [Nat.add_zero, colSum] at hc0 ho1
    rw [ro_one x.pa s.regs.rdi.toBitVec s.regs.r10.toBitVec x.a i hdi (by omega) (by omega),
      words_cell x.po s.regs.r8.toBitVec s.regs.r10.toBitVec _ (2 * i + 1) hr8 hlen]
    xrun hk
    xcut (.col i)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hr9, hsi, h1, ha53, hfit, ho53, hra, hwo, hrS⟩, ⟨hi, hdi, hr8, hcx⟩, ?_, ?_⟩
      · show (s.regs.r10.toBitVec + 1#64).toNat ≤ _; rw [hj1]; exact hlt
      · show _ = carryS x i (s.regs.r10.toBitVec + 1#64).toNat
        rw [col_hi', hj1, hr11]
        exact hc0
    · show m ⊨ _
      rw [col_lo', hr11] at hm
      simp only [Mem]
      rw [hj1, ho1, ← words_cell_set x.po s.regs.r8.toBitVec s.regs.r10.toBitVec _ (2 * i + 1) hr8 hlen,
        ro_one x.pa s.regs.rdi.toBitVec s.regs.r10.toBitVec x.a i hdi (by omega) (by omega)]
      xsep hm
    · show _ + (_ - (s.regs.r10.toBitVec + 1#64).toNat) < _
      rw [hj1]; omega
  ·
    have hge : BitVec.ult s.regs.r10.toBitVec s.regs.rcx.toBitVec = false := by assumption
    rw [hcx, ult_ofNat _ hn64] at hge
    simp only [decide_eq_false_iff_not] at hge
    have hjeq : s.regs.r10.toBitVec.toNat = x.a.length - 1 - i := by omega
    have hlen : 2 * i + 1 + s.regs.rcx.toBitVec.toNat <
        (outS x i s.regs.r10.toBitVec.toNat ++ x.o.drop (2 * x.a.length)).length := by
      rw [List.length_append, hWl]; omega
    have he : (outS x i s.regs.r10.toBitVec.toNat ++ x.o.drop (2 * x.a.length)).set (2 * i + 1 + s.regs.rcx.toBitVec.toNat)
        s.regs.r11.toBitVec = sqRows x.a (i + 1) ++ x.o.drop (2 * x.a.length) := by
      rw [hr11, hcn, List.set_append_left _ _ (by omega), hjeq]
      rfl
    rw [words_cell x.po s.regs.r8.toBitVec s.regs.rcx.toBitVec _ (2 * i + 1) hr8 hlen]
    xrun hk
    xcut (.next i)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hr9, hsi, h1, ha53, hfit, ho53, hra, hwo, hrS⟩, hi, hdi, hr8, hcx⟩
    · show m ⊨ _
      simp only [Mem]
      rw [← he, ← words_cell_set x.po s.regs.r8.toBitVec s.regs.rcx.toBitVec _ (2 * i + 1) hr8 hlen]
      xsep hm
    · show (x.a.length - i) * 2 ^ 55 < (x.a.length - i) * 2 ^ 55 + (x.a.length + 1 - s.regs.r10.toBitVec.toNat)
      omega

theorem r_col4 {k : Nat} (hk : XInfixAt code k) (x : SqArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) :
    (cuts x R ra t).Region (natSqrC.Outcome 0 x R ra t) (.col4 i) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hr9, hsi, h1, ha53, hfit, ho53, hra, hwo, hrS⟩, ⟨hi, hdi, hr8, hcx⟩, h4, hr11⟩ := hpre
  have hWl : (outS x i s.regs.r10.toBitVec.toNat).length = 2 * x.a.length := by
    simp only [outS, colLoop_length, sqRows_length]
  have hlb : (x.a.drop (i + 1)).length = x.a.length - 1 - i := by rw [List.length_drop]; omega
  have hrA : X86WP.RdOK s.regs.rdi.toBitVec (8 * (x.a.length - i)) := by rw [hdi]; exact hra.sub _ _ (by omega)
  have hwO : X86WP.WrOK s.regs.r8.toBitVec (8 * (x.o.length - (2 * i + 1))) := by rw [hr8]; exact hwo.sub _ _ (by omega)
  have hlen : 2 * i + 1 + s.regs.r10.toBitVec.toNat + 4 ≤
      (outS x i s.regs.r10.toBitVec.toNat ++ x.o.drop (2 * x.a.length)).length := by
    rw [List.length_append, hWl]; omega
  have hsum : 2 * i + 1 + s.regs.r10.toBitVec.toNat + 4 ≤ (sqRows x.a i).length := by rw [sqRows_length]; omega
  have c0 := col_carry (x.a.getD i 0#64) (x.a.drop (i + 1)) (2 * i + 1) (sqRows x.a i) s.regs.r10.toBitVec.toNat 0
    (x.o.drop (2 * x.a.length)) (by omega)
  have c1 := (col_carry (x.a.getD i 0#64) (x.a.drop (i + 1)) (2 * i + 1) (sqRows x.a i) s.regs.r10.toBitVec.toNat 1
    (x.o.drop (2 * x.a.length)) (by omega)).trans (show _ = carryS x i (s.regs.r10.toBitVec.toNat + 2) from rfl)
  have c2 := (col_carry (x.a.getD i 0#64) (x.a.drop (i + 1)) (2 * i + 1) (sqRows x.a i) s.regs.r10.toBitVec.toNat 2
    (x.o.drop (2 * x.a.length)) (by omega)).trans (show _ = carryS x i (s.regs.r10.toBitVec.toNat + 3) from rfl)
  have c3 := (col_carry (x.a.getD i 0#64) (x.a.drop (i + 1)) (2 * i + 1) (sqRows x.a i) s.regs.r10.toBitVec.toNat 3
    (x.o.drop (2 * x.a.length)) (by omega)).trans (show _ = carryS x i (s.regs.r10.toBitVec.toNat + 4) from rfl)
  have hround := col_out_four (x.a.getD i 0#64) (x.a.drop (i + 1)) (2 * i + 1) (sqRows x.a i) s.regs.r10.toBitVec.toNat
    (x.o.drop (2 * x.a.length)) hsum
  simp only [Nat.add_zero, colSum] at c0 c1 c2 c3 hround
  simp only [Mem]
  rw [ro_four x.pa s.regs.rdi.toBitVec s.regs.r10.toBitVec x.a i hdi (by omega) (by omega),
    words_four x.po s.regs.r8.toBitVec s.regs.r10.toBitVec _ (2 * i + 1) hr8 hlen]
  xstep 7
  rw [hr11, col_hi', col_lo' ((x.a.drop (i + 1)).getD s.regs.r10.toBitVec.toNat 0#64) (x.a.getD i 0#64), c0]
  xstep 7
  rw [col_hi', col_lo' ((x.a.drop (i + 1)).getD (s.regs.r10.toBitVec.toNat + 1) 0#64) (x.a.getD i 0#64), c1]
  xstep 7
  rw [col_hi', col_lo' ((x.a.drop (i + 1)).getD (s.regs.r10.toBitVec.toNat + 2) 0#64) (x.a.getD i 0#64), c2]
  xstep 7
  rw [col_hi', col_lo' ((x.a.drop (i + 1)).getD (s.regs.r10.toBitVec.toNat + 3) 0#64) (x.a.getD i 0#64), c3]
  have hj4 : (s.regs.r10.toBitVec + 4#64).toNat = s.regs.r10.toBitVec.toNat + 4 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  xrun hk
  ·
    have h8 : s.regs.rcx.toBitVec.ult (s.regs.r10.toBitVec + 8#64) = false := by assumption
    have h8' : s.regs.r10.toBitVec.toNat + 4 + 4 ≤ x.a.length - 1 - i := by
      simp only [BitVec.ult, hcx, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h8
      omega
    xcut (.col4 i)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hr9, hsi, h1, ha53, hfit, ho53, hra, hwo, hrS⟩, ⟨hi, hdi, hr8, hcx⟩,
        by show (s.regs.r10.toBitVec + 4#64).toNat + 4 ≤ _; rw [hj4]; exact h8',
        by show _ = carryS x i (s.regs.r10.toBitVec + 4#64).toNat; rw [hj4]⟩
    · show m ⊨ _
      simp only [Mem]
      rw [hj4, hround, ← words_four_set x.po s.regs.r8.toBitVec s.regs.r10.toBitVec _ (2 * i + 1) hr8 hlen,
        ro_four x.pa s.regs.rdi.toBitVec s.regs.r10.toBitVec x.a i hdi (by omega) (by omega)]
      xsep hm
    · show _ + (_ - (s.regs.r10.toBitVec + 4#64).toNat) < _
      rw [hj4]; omega
  ·
    xcut (.col i)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hr9, hsi, h1, ha53, hfit, ho53, hra, hwo, hrS⟩, ⟨hi, hdi, hr8, hcx⟩,
        by show (s.regs.r10.toBitVec + 4#64).toNat ≤ _; rw [hj4]; exact h4,
        by show _ = carryS x i (s.regs.r10.toBitVec + 4#64).toNat; rw [hj4]⟩
    · show m ⊨ _
      simp only [Mem]
      rw [hj4, hround, ← words_four_set x.po s.regs.r8.toBitVec s.regs.r10.toBitVec _ (2 * i + 1) hr8 hlen,
        ro_four x.pa s.regs.rdi.toBitVec s.regs.r10.toBitVec x.a i hdi (by omega) (by omega)]
      xsep hm
    · show _ + (_ - (s.regs.r10.toBitVec + 4#64).toNat) < _
      rw [hj4]; omega

end ConLecheX86.F2.Prove.Nat.Sqr
