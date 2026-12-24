import ConLecheX86.Prove.Nat.Mul
import ConLecheX86.Prove.Nat.Limbs
import ConLecheX86.F2.Prove.Nat.SqrSpec

open Kraken.X64

namespace ConLecheX86.F2.Prove.Nat.Sqr

open ConLecheX86.Prove.Nat ConLecheX86.Limbs
open ConLecheX86.Prove.Nat.Mul (colLoop colStep colLoop_length colLoop_getD_of_ge colLoop_value natOfWords_set
  natOfWords_mul_ge getD_append_left)

/-! ## The rows -/

abbrev sqRow (a : List (BitVec 64)) (i : Nat) (W : List (BitVec 64)) (j : Nat) : List (BitVec 64) × BitVec 64 :=
  colLoop (a.getD i 0#64) (a.drop (i + 1)) (2 * i + 1) W j

/-- The out words after `i` rows: the cleared buffer, then per row its columns and the carry behind them. -/
def sqRows (a : List (BitVec 64)) : Nat → List (BitVec 64)
  | 0 => List.replicate (2 * a.length) 0#64
  | i + 1 => (sqRow a i (sqRows a i) (a.length - 1 - i)).1.set (2 * i + 1 + (a.length - 1 - i))
      (sqRow a i (sqRows a i) (a.length - 1 - i)).2

theorem sqRows_length (a : List (BitVec 64)) : ∀ i, (sqRows a i).length = 2 * a.length
  | 0 => by simp [sqRows]
  | i + 1 => by simp only [sqRows, List.length_set, colLoop_length]; exact sqRows_length a i

/-- The words at and past place `i + n` are still zero after `i` rows. -/
theorem sqRows_zero (a : List (BitVec 64)) : ∀ i p, i ≤ a.length → i + a.length ≤ p → (sqRows a i).getD p 0#64 = 0#64
  | 0, p, _, _ => by
    simp only [sqRows, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  | i + 1, p, hi, hp => by
    simp only [sqRows]
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD,
      colLoop_getD_of_ge _ _ _ _ _ _ (by omega)]
    exact sqRows_zero a i p (by omega) (by omega)

/-- The mixed products of the first `i` rows, in numbers. -/
def mixed (a : List (BitVec 64)) : Nat → Nat
  | 0 => 0
  | i + 1 => mixed a i + 2 ^ (64 * (2 * i + 1)) * ((a.getD i 0#64).toNat * natOfWords (a.drop (i + 1)))

/-- The squares of the first `i` words, in numbers. -/
def squares (a : List (BitVec 64)) : Nat → Nat
  | 0 => 0
  | i + 1 => squares a i + 2 ^ (64 * (2 * i)) * ((a.getD i 0#64).toNat * (a.getD i 0#64).toNat)

theorem natOfWords_zeros (n : Nat) : natOfWords (List.replicate n 0#64) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

/-- The value of the rows. -/
theorem sqRows_value (a : List (BitVec 64)) : ∀ i, i ≤ a.length → natOfWords (sqRows a i) = mixed a i
  | 0, _ => by simp only [sqRows, mixed]; exact natOfWords_zeros _
  | i + 1, hi => by
    have ih := sqRows_value a i (by omega)
    have hlen := sqRows_length a i
    simp only [sqRows, mixed]
    have hcl := colLoop_length (a.getD i 0#64) (a.drop (i + 1)) (2 * i + 1) (sqRows a i) (a.length - 1 - i)
    have hcv := colLoop_value (a.getD i 0#64) (a.drop (i + 1)) (2 * i + 1) (sqRows a i) (a.length - 1 - i) (by omega)
    have h0 := colLoop_getD_of_ge (a.getD i 0#64) (a.drop (i + 1)) (2 * i + 1) (sqRows a i) (a.length - 1 - i)
      (2 * i + 1 + (a.length - 1 - i)) (Nat.le_refl _)
    rw [sqRows_zero a i (2 * i + 1 + (a.length - 1 - i)) (by omega) (by omega)] at h0
    rw [List.take_of_length_le (by rw [List.length_drop]; omega), ih] at hcv
    simp only [sqRow]
    generalize (colLoop (a.getD i 0#64) (a.drop (i + 1)) (2 * i + 1) (sqRows a i) (a.length - 1 - i)) = C at hcl hcv h0 ⊢
    have hset := natOfWords_set C.1 (2 * i + 1 + (a.length - 1 - i)) C.2 (by omega)
    rw [h0] at hset
    simp only [BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero] at hset
    rw [hset, Nat.mul_comm (2 ^ (64 * (2 * i + 1 + (a.length - 1 - i)))), hcv]

/-- The columns of a row whose word is zero change no word and leave no carry. -/
theorem colLoop_zero (b : List (BitVec 64)) (i : Nat) (W : List (BitVec 64)) :
    ∀ j, i + j ≤ W.length → colLoop 0#64 b i W j = (W, 0#64)
  | 0, _ => rfl
  | j + 1, h => by
    rw [colLoop, colLoop_zero b i W j (by omega)]
    simp only [colStep, BitVec.toNat_zero, Nat.mul_zero, Nat.zero_add]
    have hj : i + j < W.length := by omega
    refine Prod.ext ?_ ?_
    · simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact List.set_getElem_self hj
    · simp only []
      rw [Nat.div_eq_of_lt (W.getD (i + j) 0#64).isLt]

/-- A row whose word is zero leaves the out words as they are. -/
theorem sqRows_skip (a : List (BitVec 64)) (i : Nat) (hi : i < a.length) (hz : a.getD i 0#64 = 0#64) :
    sqRows a (i + 1) = sqRows a i := by
  have hlen := sqRows_length a i
  have h0 := sqRows_zero a i (2 * i + 1 + (a.length - 1 - i)) (by omega) (by omega)
  have hp : 2 * i + 1 + (a.length - 1 - i) < (sqRows a i).length := by omega
  simp only [sqRows, sqRow]
  rw [hz, colLoop_zero _ _ _ _ (by omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some] at h0
  simp only []
  conv => lhs; rw [← h0]
  exact List.set_getElem_self hp

/-! ## The square of a number from its words -/

theorem split_step (x S T P s m : Nat) :
    S * S * (P * T * T) + (s + P * (x * x)) + 2 * (m + P * T * (x * S)) = (x + T * S) * (x + T * S) * P + s + 2 * m := by
  grind

/-- After `i` words: what is left is the square of the words from `i` on. -/
theorem square_split (a : List (BitVec 64)) : ∀ i, i ≤ a.length →
    natOfWords (a.drop i) * natOfWords (a.drop i) * 2 ^ (64 * (2 * i)) + squares a i + 2 * mixed a i =
      natOfWords a * natOfWords a
  | 0, _ => by simp [squares, mixed]
  | i + 1, hi => by
    have ih := square_split a i (by omega)
    rw [natOfWords_drop_succ a i (by omega)] at ih
    rw [← ih]
    simp only [squares, mixed]
    have e1 : 2 ^ (64 * (2 * i + 1)) = 2 ^ (64 * (2 * i)) * 2 ^ 64 := by
      rw [show 64 * (2 * i + 1) = 64 * (2 * i) + 64 by omega, Nat.pow_add]
    have e2 : 2 ^ (64 * (2 * (i + 1))) = 2 ^ (64 * (2 * i)) * 2 ^ 64 * 2 ^ 64 := by
      rw [show 64 * (2 * (i + 1)) = 64 * (2 * i) + 64 + 64 by omega, Nat.pow_add, Nat.pow_add]
    rw [e1, e2]
    exact split_step _ _ _ _ _ _

/-- Twice the mixed products and the squares. -/
theorem square_eq (a : List (BitVec 64)) : squares a a.length + 2 * mixed a a.length = natOfWords a * natOfWords a := by
  have h := square_split a a.length (Nat.le_refl _)
  rw [List.drop_length] at h
  simpa using h

/-- The last word has no mixed products of its own. -/
theorem mixed_last (a : List (BitVec 64)) (h : 1 ≤ a.length) : mixed a (a.length - 1) = mixed a a.length := by
  conv => rhs; rw [show a.length = a.length - 1 + 1 by omega]
  simp only [mixed]
  rw [show a.length - 1 + 1 = a.length by omega, List.drop_length]
  simp

/-! ## The doubling with the squares -/

/-- The number whose three words a round of the last loop leaves: twice the pair of out words, the square, the carry. -/
def twoSum (x : BitVec 64) (w0 w1 c : BitVec 64) : Nat :=
  2 * (w0.toNat + 2 ^ 64 * w1.toNat) + x.toNat * x.toNat + c.toNat

/-- The out words and the carry after `i` rounds, from the words `X` behind the rows. -/
def twoLoop (a X : List (BitVec 64)) : Nat → List (BitVec 64) × BitVec 64
  | 0 => (X, 0#64)
  | i + 1 =>
    let u := twoSum (a.getD i 0#64) ((twoLoop a X i).1.getD (2 * i) 0#64) ((twoLoop a X i).1.getD (2 * i + 1) 0#64)
      (twoLoop a X i).2
    (((twoLoop a X i).1.set (2 * i) (BitVec.ofNat 64 u)).set (2 * i + 1) (BitVec.ofNat 64 (u / 2 ^ 64)),
      BitVec.ofNat 64 (u / 2 ^ 128))

theorem twoLoop_length (a X : List (BitVec 64)) : ∀ i, (twoLoop a X i).1.length = X.length
  | 0 => rfl
  | i + 1 => by simp only [twoLoop, List.length_set]; exact twoLoop_length a X i

theorem twoLoop_getD_of_ge (a X : List (BitVec 64)) : ∀ i p, 2 * i ≤ p → (twoLoop a X i).1.getD p 0#64 = X.getD p 0#64
  | 0, _, _ => rfl
  | i + 1, p, hp => by
    simp only [twoLoop]
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      ← List.getD_eq_getElem?_getD]
    exact twoLoop_getD_of_ge a X i p (by omega)

/-- With a carry of at most 2 the sum has a third word of at most 2. -/
theorem twoSum_lt (x w0 w1 c : BitVec 64) (hc : c.toNat ≤ 2) : twoSum x w0 w1 c < 3 * 2 ^ 128 := by
  have h0 := w0.isLt; have h1 := w1.isLt; have hx := x.isLt
  have h1' : x.toNat * x.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (2 ^ 64 - 1) * (2 ^ 64 - 1) = 2 ^ 128 - 2 ^ 65 + 1 := by decide
  rw [h2] at h1'
  simp only [twoSum]
  omega

theorem twoLoop_carry (a X : List (BitVec 64)) : ∀ i, (twoLoop a X i).2.toNat ≤ 2
  | 0 => by simp [twoLoop]
  | i + 1 => by
    have h := twoSum_lt (a.getD i 0#64) ((twoLoop a X i).1.getD (2 * i) 0#64) ((twoLoop a X i).1.getD (2 * i + 1) 0#64)
      (twoLoop a X i).2 (twoLoop_carry a X i)
    simp only [twoLoop, BitVec.toNat_ofNat]
    generalize twoSum _ _ _ _ = u at h ⊢
    omega

theorem getD_set_self {l : List (BitVec 64)} {n : Nat} {v : BitVec 64} (h : n < l.length) : (l.set n v).getD n 0#64 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

theorem getD_set_ne {l : List (BitVec 64)} {n p : Nat} {v : BitVec 64} (h : n ≠ p) : (l.set n v).getD p 0#64 = l.getD p 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne h, ← List.getD_eq_getElem?_getD]

/-- One round, in numbers: `u` in three words of base `T`, at place `P`. -/
theorem two_step (P T V X s c0 w0 w1 x u l m h : Nat) (hu : u = 2 * (w0 + T * w1) + x + c0) (hs : u = l + T * m + T * T * h)
    (hv : V + c0 * P = 2 * X + s) :
    V + P * l + P * T * m + h * (P * T * T) = 2 * (X + P * w0 + P * T * w1) + (s + P * x) := by
  have h1 : P * u = P * l + P * T * m + h * (P * T * T) := by rw [hs]; grind
  have h2 : P * u = 2 * (P * w0 + P * T * w1) + P * x + c0 * P := by rw [hu]; grind
  omega

/-- The value of the rounds: the words done and the carry hold twice what stood there, and the squares. -/
theorem twoLoop_value (a X : List (BitVec 64)) : ∀ i, 2 * i ≤ X.length →
    natOfWords ((twoLoop a X i).1.take (2 * i)) + (twoLoop a X i).2.toNat * 2 ^ (64 * (2 * i)) =
      2 * natOfWords (X.take (2 * i)) + squares a i
  | 0, _ => by simp [twoLoop, squares]
  | i + 1, hi => by
    have ih := twoLoop_value a X i (by omega)
    have hlen := twoLoop_length a X i
    have hc := twoLoop_carry a X i
    have g0 := twoLoop_getD_of_ge a X i (2 * i) (Nat.le_refl _)
    have g1 := twoLoop_getD_of_ge a X i (2 * i + 1) (by omega)
    have hlt := twoSum_lt (a.getD i 0#64) (X.getD (2 * i) 0#64) (X.getD (2 * i + 1) 0#64) (twoLoop a X i).2 hc
    simp only [twoLoop, squares]
    rw [g0, g1]
    generalize hC : (twoLoop a X i).1 = C at ih hlen
    generalize hk : (twoLoop a X i).2 = c at ih hc hlt
    generalize hu : twoSum (a.getD i 0#64) (X.getD (2 * i) 0#64) (X.getD (2 * i + 1) 0#64) c = u at hlt
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega, natOfWords_take_succ, natOfWords_take_succ, natOfWords_take_succ X,
      natOfWords_take_succ X, getD_set_self (by rw [List.length_set]; omega), getD_set_ne (by omega), getD_set_self (by omega),
      List.take_set_of_le (by omega), List.take_set_of_le (by omega)]
    have e1 : 2 ^ (64 * (2 * i + 1)) = 2 ^ (64 * (2 * i)) * 2 ^ 64 := by
      rw [show 64 * (2 * i + 1) = 64 * (2 * i) + 64 by omega, Nat.pow_add]
    have e2 : 2 ^ (64 * (2 * i + 1 + 1)) = 2 ^ (64 * (2 * i)) * 2 ^ 64 * 2 ^ 64 := by
      rw [show 64 * (2 * i + 1 + 1) = 64 * (2 * i) + 64 + 64 by omega, Nat.pow_add, Nat.pow_add]
    rw [e1, e2]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show u / 2 ^ 128 < 2 ^ 64 by omega)]
    refine two_step _ _ _ _ _ c.toNat _ _ _ u _ _ _ (by rw [← hu]; rfl) ?_ ih
    omega

/-! ## The result -/

/-- The words that `nat_sqr` leaves in `out[0, 2 n)`. -/
def sqrWords (a : List (BitVec 64)) : List (BitVec 64) := (twoLoop a (sqRows a (a.length - 1)) a.length).1

theorem sqrWords_length (a : List (BitVec 64)) : (sqrWords a).length = 2 * a.length := by
  simp only [sqrWords, twoLoop_length, sqRows_length]

theorem sqr_value (a : List (BitVec 64)) (h : 1 ≤ a.length) : natOfWords (sqrWords a) = natOfWords a * natOfWords a := by
  have hl := sqRows_length a (a.length - 1)
  have hv := twoLoop_value a (sqRows a (a.length - 1)) a.length (by omega)
  rw [List.take_of_length_le (by rw [twoLoop_length]; omega), List.take_of_length_le (by omega),
    sqRows_value a (a.length - 1) (by omega), mixed_last a h, Nat.add_comm (2 * _), square_eq] at hv
  have hlt := natOfWords_lt a
  have h2 : natOfWords a * natOfWords a < 2 ^ (64 * (2 * a.length)) := by
    rw [show 64 * (2 * a.length) = 64 * a.length + 64 * a.length by omega, Nat.pow_add]
    exact Nat.mul_lt_mul'' hlt hlt
  have hc : (twoLoop a (sqRows a (a.length - 1)) a.length).2.toNat = 0 := by
    rcases Nat.eq_zero_or_pos (twoLoop a (sqRows a (a.length - 1)) a.length).2.toNat with h0 | h0
    · exact h0
    · have := Nat.mul_le_mul_right (2 ^ (64 * (2 * a.length))) h0
      rw [Nat.succ_mul, Nat.zero_mul, Nat.zero_add] at this
      omega
  rw [hc, Nat.zero_mul, Nat.add_zero] at hv
  exact hv

theorem sqr_result_nofit (x : SqArgs) (h : x.o.length < 2 * x.a.length) : SqrResult x NOFIT x.o :=
  ⟨rfl, by rw [ite_eq_left h]; exact ⟨rfl, rfl⟩⟩

/-- The top word is not 0: `r = 2 n`. -/
theorem sqr_result_top (x : SqArgs) (hfit : 2 * x.a.length ≤ x.o.length) (hn : 2 * x.a.length < 2 ^ 64) (hpos : 1 ≤ x.a.length)
    (htop : (sqrWords x.a).getD (2 * x.a.length - 1) 0#64 ≠ 0#64) :
    SqrResult x (BitVec.ofNat 64 (2 * x.a.length)) (sqrWords x.a ++ x.o.drop (2 * x.a.length)) := by
  have hl := sqrWords_length x.a
  have hv := sqr_value x.a hpos
  have hr : (BitVec.ofNat 64 (2 * x.a.length)).toNat = 2 * x.a.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
  refine ⟨by rw [List.length_append, List.length_drop, hl]; omega, ?_⟩
  rw [ite_eq_right (Nat.not_lt.mpr hfit), hr]
  refine ⟨Nat.le_refl _, ?_, List.drop_left' hl, fun _ => ?_⟩
  · rw [List.take_left' hl, hv, Nat.pow_two]
  · rw [List.take_left' hl]
    apply canonical_of_ge
    refine Or.inr ?_
    have hs := natOfWords_take_succ (sqrWords x.a) (2 * x.a.length - 1)
    rw [show 2 * x.a.length - 1 + 1 = 2 * x.a.length by omega, List.take_of_length_le (by omega)] at hs
    have h1 : 1 ≤ ((sqrWords x.a).getD (2 * x.a.length - 1) 0#64).toNat := by
      rcases Nat.eq_zero_or_pos ((sqrWords x.a).getD (2 * x.a.length - 1) 0#64).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) htop
      · exact h
    rw [hl, hs]
    have := Nat.mul_le_mul_left (2 ^ (64 * (2 * x.a.length - 1))) h1
    rw [Nat.mul_one] at this
    omega

/-- The top word is 0: `r = 2 n - 1`; the word below it is not 0 for a canonical `a`. -/
theorem sqr_result_dec (x : SqArgs) (hfit : 2 * x.a.length ≤ x.o.length) (hn : 2 * x.a.length < 2 ^ 64) (hpos : 1 ≤ x.a.length)
    (htop : (sqrWords x.a).getD (2 * x.a.length - 1) 0#64 = 0#64) :
    SqrResult x (BitVec.ofNat 64 (2 * x.a.length) - 1#64) (sqrWords x.a ++ x.o.drop (2 * x.a.length)) := by
  have hl := sqrWords_length x.a
  have hv := sqr_value x.a hpos
  have hr : (BitVec.ofNat 64 (2 * x.a.length) - 1#64).toNat = 2 * x.a.length - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hs := natOfWords_take_succ (sqrWords x.a) (2 * x.a.length - 1)
  rw [show 2 * x.a.length - 1 + 1 = 2 * x.a.length by omega, List.take_of_length_le (by omega), htop] at hs
  simp only [BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero] at hs
  have ht : (sqrWords x.a ++ x.o.drop (2 * x.a.length)).take (2 * x.a.length - 1) = (sqrWords x.a).take (2 * x.a.length - 1) :=
    List.take_append_of_le_length (by omega)
  refine ⟨by rw [List.length_append, List.length_drop, hl]; omega, ?_⟩
  rw [ite_eq_right (Nat.not_lt.mpr hfit), hr]
  refine ⟨by omega, ?_, List.drop_left' hl, fun hca => ?_⟩
  · rw [ht, ← hs, hv, Nat.pow_two]
  · rw [ht]
    apply canonical_of_ge
    refine Or.inr ?_
    have hane : x.a ≠ [] := fun h => by rw [h] at hpos; simp at hpos
    have hge := natOfWords_mul_ge x.a x.a hca hca hane hane
    rw [List.length_take, hl, ← hs, hv, Nat.min_eq_left (by omega),
      show 2 * x.a.length - 1 - 1 = x.a.length + x.a.length - 2 by omega]
    exact hge

end ConLecheX86.F2.Prove.Nat.Sqr
