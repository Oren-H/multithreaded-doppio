import ConLecheX86.Hand.Prove.F1.PsLinesPredict

open Kraken.X64

namespace ConLecheX86.Hand.Prove.F1.PsLinesCarry

open ConLecheX86.Hand.Prove.F1.PsLinesPredict (enc8 enc8_toNat)

/-- The word the carry block leaves in `r13`, from `r13 = r`. -/
def carryW (r : BitVec 64) : BitVec 64 :=
  let a := r + 1#64 + 0xC6C6C6C6C6C6C6C6#64
  a - ((a &&& 0x8080808080808080#64) >>> 7) * 246#64 + 0x3030303030303030#64

/-- The carry block's last three steps, from the sum `a`. -/
def carryF (a : BitVec 64) : BitVec 64 :=
  a - ((a &&& 0x8080808080808080#64) >>> 7) * 246#64 + 0x3030303030303030#64

/-! ## Bytes and `&&&` -/

/-- `&&&` on a low byte and the rest. -/
theorem land_byte (a b c m : Nat) (hb : b < 256) (hm : m < 256) :
    (b + 256 * a) &&& (m + 256 * c) = (b &&& m) + 256 * (a &&& c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e1 : b + 256 * a = 2 ^ 8 * a + b := by omega
  have e2 : m + 256 * c = 2 ^ 8 * c + m := by omega
  have hbm : b &&& m < 2 ^ 8 := Nat.and_lt_two_pow _ (by omega)
  have e3 : (b &&& m) + 256 * (a &&& c) = 2 ^ 8 * (a &&& c) + (b &&& m) := by omega
  rw [e1, e2, e3, Nat.testBit_and, Nat.testBit_two_pow_mul_add a (by omega : b < 2 ^ 8),
    Nat.testBit_two_pow_mul_add c (by omega : m < 2 ^ 8), Nat.testBit_two_pow_mul_add _ hbm]
  by_cases h : i < 8 <;> simp [h, Nat.testBit_and]

/-- A byte's top bit. -/
theorem byte128 (b : Nat) (hb : b < 256) : b &&& 128 = b / 128 * 128 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_mul_two_pow,
    Nat.testBit_div_two_pow]
  rcases Nat.lt_trichotomy i 7 with h | h | h
  · have h1 : ¬(7 = i) := by omega
    have h2 : ¬(7 ≤ i) := by omega
    simp [h1, h2]
  · subst h
    simp
  · have h1 : ¬(7 = i) := by omega
    have h2 : 7 ≤ i := by omega
    have h3 : b.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (by
      calc (256 : Nat) = 2 ^ 8 := rfl
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)))
    have h4 : i - 7 + 7 = i := by omega
    simp [h1, h2, h3, h4]

/-- `&&& 0x8080808080808080` on eight bytes: each byte's top bit. -/
theorem and_M8 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256)
    (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256) :
    (a0 + 256 * (a1 + 256 * (a2 + 256 * (a3 + 256 * (a4 + 256 * (a5 + 256 * (a6 + 256 * (a7)))))))) &&&
        9259542123273814144 =
      a0 / 128 * 128 + 256 * (a1 / 128 * 128 + 256 * (a2 / 128 * 128 + 256 * (a3 / 128 * 128 + 256 * (a4 / 128 * 128 +
          256 * (a5 / 128 * 128 + 256 * (a6 / 128 * 128 + 256 * (a7 / 128 * 128))))))) := by
  have hM : (9259542123273814144 : Nat) = 128 + 256 * (128 + 256 * (128 + 256 * (128 + 256 * (128 + 256 * (128 + 256 *
      (128 + 256 * (128))))))) := by decide
  rw [hM, land_byte _ _ _ 128 h0 (by decide), land_byte _ _ _ 128 h1 (by decide), land_byte _ _ _ 128 h2 (by decide),
    land_byte _ _ _ 128 h3 (by decide), land_byte _ _ _ 128 h4 (by decide), land_byte _ _ _ 128 h5 (by decide),
    land_byte _ _ _ 128 h6 (by decide), byte128 a0 h0, byte128 a1 h1, byte128 a2 h2, byte128 a3 h3, byte128 a4 h4,
    byte128 a5 h5, byte128 a6 h6, byte128 a7 h7]

/-! ## Digits -/

/-- The number with the decimal digits `d0` (the last) to `d7`. -/
def num8 (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat :=
  d0 + 10 * (d1 + 10 * (d2 + 10 * (d3 + 10 * (d4 + 10 * (d5 + 10 * (d6 + 10 * (d7)))))))

/-- A number below `10^8` from its digits. -/
theorem digits_of (w : Nat) (hw : w < 10 ^ 8) :
    w = num8 (w % 10) (w / 10 % 10) (w / 10 ^ 2 % 10) (w / 10 ^ 3 % 10) (w / 10 ^ 4 % 10) (w / 10 ^ 5 % 10)
      (w / 10 ^ 6 % 10) (w / 10 ^ 7 % 10) := by
  have s0 : w = w % 10 + 10 * (w / 10) := (Nat.mod_add_div w 10).symm
  have s1 : w / 10 = w / 10 % 10 + 10 * (w / 10 ^ 2) := by
    rw [show (10 : Nat) ^ 2 = 10 * 10 from rfl, ← Nat.div_div_eq_div_mul]; omega
  have s2 : w / 10 ^ 2 = w / 10 ^ 2 % 10 + 10 * (w / 10 ^ 3) := by
    rw [show (10 : Nat) ^ 3 = 10 ^ 2 * 10 from rfl, ← Nat.div_div_eq_div_mul]; omega
  have s3 : w / 10 ^ 3 = w / 10 ^ 3 % 10 + 10 * (w / 10 ^ 4) := by
    rw [show (10 : Nat) ^ 4 = 10 ^ 3 * 10 from rfl, ← Nat.div_div_eq_div_mul]; omega
  have s4 : w / 10 ^ 4 = w / 10 ^ 4 % 10 + 10 * (w / 10 ^ 5) := by
    rw [show (10 : Nat) ^ 5 = 10 ^ 4 * 10 from rfl, ← Nat.div_div_eq_div_mul]; omega
  have s5 : w / 10 ^ 5 = w / 10 ^ 5 % 10 + 10 * (w / 10 ^ 6) := by
    rw [show (10 : Nat) ^ 6 = 10 ^ 5 * 10 from rfl, ← Nat.div_div_eq_div_mul]; omega
  have s6 : w / 10 ^ 6 = w / 10 ^ 6 % 10 + 10 * (w / 10 ^ 7) := by
    rw [show (10 : Nat) ^ 7 = 10 ^ 6 * 10 from rfl, ← Nat.div_div_eq_div_mul]; omega
  have s7 : w / 10 ^ 7 % 10 = w / 10 ^ 7 := by
    have : w / 10 ^ 7 < 10 := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ]; exact hw)
    omega
  unfold num8
  omega

/-- `enc8` of a number from its digits. -/
theorem enc8_num8 (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) (h0 : d0 < 10) (h1 : d1 < 10) (h2 : d2 < 10) (h3 : d3 < 10)
    (h4 : d4 < 10) (h5 : d5 < 10) (h6 : d6 < 10) (h7 : d7 < 10) :
    (enc8 (num8 d0 d1 d2 d3 d4 d5 d6 d7)).toNat = (0x30 + d0) + 256 * ((0x30 + d1) + 256 * ((0x30 + d2) + 256 * ((0x30
        + d3) + 256 * ((0x30 + d4) + 256 * ((0x30 + d5) + 256 * ((0x30 + d6) + 256 * ((0x30 + d7)))))))) := by
  have e0 : num8 d0 d1 d2 d3 d4 d5 d6 d7 % 10 = d0 := by unfold num8; omega
  have e1 : num8 d0 d1 d2 d3 d4 d5 d6 d7 / 10 % 10 = d1 := by unfold num8; omega
  have e2 : num8 d0 d1 d2 d3 d4 d5 d6 d7 / 10 ^ 2 % 10 = d2 := by unfold num8; omega
  have e3 : num8 d0 d1 d2 d3 d4 d5 d6 d7 / 10 ^ 3 % 10 = d3 := by unfold num8; omega
  have e4 : num8 d0 d1 d2 d3 d4 d5 d6 d7 / 10 ^ 4 % 10 = d4 := by unfold num8; omega
  have e5 : num8 d0 d1 d2 d3 d4 d5 d6 d7 / 10 ^ 5 % 10 = d5 := by unfold num8; omega
  have e6 : num8 d0 d1 d2 d3 d4 d5 d6 d7 / 10 ^ 6 % 10 = d6 := by unfold num8; omega
  have e7 : num8 d0 d1 d2 d3 d4 d5 d6 d7 / 10 ^ 7 % 10 = d7 := by unfold num8; omega
  rw [enc8_toNat, e0, e1, e2, e3, e4, e5, e6, e7]

/-! ## The carry -/

set_option maxHeartbeats 4000000 in
/-- **The carry block on the word of a number from its digits**, not all of them 9. -/
theorem carry_num8 (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) (h0 : d0 < 10) (h1 : d1 < 10) (h2 : d2 < 10) (h3 : d3 < 10)
    (h4 : d4 < 10) (h5 : d5 < 10) (h6 : d6 < 10) (h7 : d7 < 10)
    (hn : ¬(d0 = 9 ∧ d1 = 9 ∧ d2 = 9 ∧ d3 = 9 ∧ d4 = 9 ∧ d5 = 9 ∧ d6 = 9 ∧ d7 = 9)) :
    carryW (enc8 (num8 d0 d1 d2 d3 d4 d5 d6 d7)) = enc8 (num8 d0 d1 d2 d3 d4 d5 d6 d7 + 1) := by
  have hR := enc8_num8 d0 d1 d2 d3 d4 d5 d6 d7 h0 h1 h2 h3 h4 h5 h6 h7
  generalize enc8 (num8 d0 d1 d2 d3 d4 d5 d6 d7) = r at hR ⊢
  show carryF (r + 1#64 + 0xC6C6C6C6C6C6C6C6#64) = _
  generalize ha : r + 1#64 + 0xC6C6C6C6C6C6C6C6#64 = a
  have hat0 : a.toNat = (r.toNat + 1 + 0xC6C6C6C6C6C6C6C6) % 2 ^ 64 := by
    rw [← ha, BitVec.toNat_add, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toNat_eq
  unfold carryF
  rcases (by omega : d0 ≠ 9 ∨ d0 = 9) with c0 | c0
  · have he : num8 d0 d1 d2 d3 d4 d5 d6 d7 + 1 = num8 (d0 + 1) d1 d2 d3 d4 d5 d6 d7 := by unfold num8; omega
    rw [he, enc8_num8 (d0 + 1) d1 d2 d3 d4 d5 d6 d7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)]
    have hat : a.toNat = (247 + d0) + 256 * ((246 + d1) + 256 * ((246 + d2) + 256 * ((246 + d3) + 256 * ((246 + d4) +
        256 * ((246 + d5) + 256 * ((246 + d6) + 256 * ((246 + d7)))))))) := by rw [hat0, hR]; omega
    have hand : (a &&& 0x8080808080808080#64).toNat = (247 + d0) / 128 * 128 + 256 * ((246 + d1) / 128 * 128 + 256 *
        ((246 + d2) / 128 * 128 + 256 * ((246 + d3) / 128 * 128 + 256 * ((246 + d4) / 128 * 128 + 256 * ((246 + d5) /
        128 * 128 + 256 * ((246 + d6) / 128 * 128 + 256 * ((246 + d7) / 128 * 128))))))) := by
      rw [BitVec.toNat_and, hat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : (9259542123273814144 : Nat) < 2 ^
          64)]
      exact and_M8 _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by
          omega)
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ushiftRight, hand, hat]
    simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  rcases (by omega : d1 ≠ 9 ∨ d1 = 9) with c1 | c1
  · have he : num8 d0 d1 d2 d3 d4 d5 d6 d7 + 1 = num8 0 (d1 + 1) d2 d3 d4 d5 d6 d7 := by unfold num8; omega
    rw [he, enc8_num8 0 (d1 + 1) d2 d3 d4 d5 d6 d7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)]
    have hat : a.toNat = 0 + 256 * ((247 + d1) + 256 * ((246 + d2) + 256 * ((246 + d3) + 256 * ((246 + d4) + 256 *
        ((246 + d5) + 256 * ((246 + d6) + 256 * ((246 + d7)))))))) := by rw [hat0, hR]; omega
    have hand : (a &&& 0x8080808080808080#64).toNat = 0 / 128 * 128 + 256 * ((247 + d1) / 128 * 128 + 256 * ((246 +
        d2) / 128 * 128 + 256 * ((246 + d3) / 128 * 128 + 256 * ((246 + d4) / 128 * 128 + 256 * ((246 + d5) / 128 *
        128 + 256 * ((246 + d6) / 128 * 128 + 256 * ((246 + d7) / 128 * 128))))))) := by
      rw [BitVec.toNat_and, hat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : (9259542123273814144 : Nat) < 2 ^
          64)]
      exact and_M8 _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by
          omega)
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ushiftRight, hand, hat]
    simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  rcases (by omega : d2 ≠ 9 ∨ d2 = 9) with c2 | c2
  · have he : num8 d0 d1 d2 d3 d4 d5 d6 d7 + 1 = num8 0 0 (d2 + 1) d3 d4 d5 d6 d7 := by unfold num8; omega
    rw [he, enc8_num8 0 0 (d2 + 1) d3 d4 d5 d6 d7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)]
    have hat : a.toNat = 0 + 256 * (0 + 256 * ((247 + d2) + 256 * ((246 + d3) + 256 * ((246 + d4) + 256 * ((246 + d5)
        + 256 * ((246 + d6) + 256 * ((246 + d7)))))))) := by rw [hat0, hR]; omega
    have hand : (a &&& 0x8080808080808080#64).toNat = 0 / 128 * 128 + 256 * (0 / 128 * 128 + 256 * ((247 + d2) / 128 *
        128 + 256 * ((246 + d3) / 128 * 128 + 256 * ((246 + d4) / 128 * 128 + 256 * ((246 + d5) / 128 * 128 + 256 *
        ((246 + d6) / 128 * 128 + 256 * ((246 + d7) / 128 * 128))))))) := by
      rw [BitVec.toNat_and, hat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : (9259542123273814144 : Nat) < 2 ^
          64)]
      exact and_M8 _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by
          omega)
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ushiftRight, hand, hat]
    simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  rcases (by omega : d3 ≠ 9 ∨ d3 = 9) with c3 | c3
  · have he : num8 d0 d1 d2 d3 d4 d5 d6 d7 + 1 = num8 0 0 0 (d3 + 1) d4 d5 d6 d7 := by unfold num8; omega
    rw [he, enc8_num8 0 0 0 (d3 + 1) d4 d5 d6 d7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by
        omega) (by omega)]
    have hat : a.toNat = 0 + 256 * (0 + 256 * (0 + 256 * ((247 + d3) + 256 * ((246 + d4) + 256 * ((246 + d5) + 256 *
        ((246 + d6) + 256 * ((246 + d7)))))))) := by rw [hat0, hR]; omega
    have hand : (a &&& 0x8080808080808080#64).toNat = 0 / 128 * 128 + 256 * (0 / 128 * 128 + 256 * (0 / 128 * 128 +
        256 * ((247 + d3) / 128 * 128 + 256 * ((246 + d4) / 128 * 128 + 256 * ((246 + d5) / 128 * 128 + 256 * ((246 +
        d6) / 128 * 128 + 256 * ((246 + d7) / 128 * 128))))))) := by
      rw [BitVec.toNat_and, hat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : (9259542123273814144 : Nat) < 2 ^
          64)]
      exact and_M8 _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by
          omega)
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ushiftRight, hand, hat]
    simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  rcases (by omega : d4 ≠ 9 ∨ d4 = 9) with c4 | c4
  · have he : num8 d0 d1 d2 d3 d4 d5 d6 d7 + 1 = num8 0 0 0 0 (d4 + 1) d5 d6 d7 := by unfold num8; omega
    rw [he, enc8_num8 0 0 0 0 (d4 + 1) d5 d6 d7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by
        omega) (by omega)]
    have hat : a.toNat = 0 + 256 * (0 + 256 * (0 + 256 * (0 + 256 * ((247 + d4) + 256 * ((246 + d5) + 256 * ((246 +
        d6) + 256 * ((246 + d7)))))))) := by rw [hat0, hR]; omega
    have hand : (a &&& 0x8080808080808080#64).toNat = 0 / 128 * 128 + 256 * (0 / 128 * 128 + 256 * (0 / 128 * 128 +
        256 * (0 / 128 * 128 + 256 * ((247 + d4) / 128 * 128 + 256 * ((246 + d5) / 128 * 128 + 256 * ((246 + d6) / 128
        * 128 + 256 * ((246 + d7) / 128 * 128))))))) := by
      rw [BitVec.toNat_and, hat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : (9259542123273814144 : Nat) < 2 ^
          64)]
      exact and_M8 _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by
          omega)
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ushiftRight, hand, hat]
    simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  rcases (by omega : d5 ≠ 9 ∨ d5 = 9) with c5 | c5
  · have he : num8 d0 d1 d2 d3 d4 d5 d6 d7 + 1 = num8 0 0 0 0 0 (d5 + 1) d6 d7 := by unfold num8; omega
    rw [he, enc8_num8 0 0 0 0 0 (d5 + 1) d6 d7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by
        omega) (by omega)]
    have hat : a.toNat = 0 + 256 * (0 + 256 * (0 + 256 * (0 + 256 * (0 + 256 * ((247 + d5) + 256 * ((246 + d6) + 256 *
        ((246 + d7)))))))) := by rw [hat0, hR]; omega
    have hand : (a &&& 0x8080808080808080#64).toNat = 0 / 128 * 128 + 256 * (0 / 128 * 128 + 256 * (0 / 128 * 128 +
        256 * (0 / 128 * 128 + 256 * (0 / 128 * 128 + 256 * ((247 + d5) / 128 * 128 + 256 * ((246 + d6) / 128 * 128 +
        256 * ((246 + d7) / 128 * 128))))))) := by
      rw [BitVec.toNat_and, hat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : (9259542123273814144 : Nat) < 2 ^
          64)]
      exact and_M8 _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by
          omega)
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ushiftRight, hand, hat]
    simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  rcases (by omega : d6 ≠ 9 ∨ d6 = 9) with c6 | c6
  · have he : num8 d0 d1 d2 d3 d4 d5 d6 d7 + 1 = num8 0 0 0 0 0 0 (d6 + 1) d7 := by unfold num8; omega
    rw [he, enc8_num8 0 0 0 0 0 0 (d6 + 1) d7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by
        omega) (by omega)]
    have hat : a.toNat = 0 + 256 * (0 + 256 * (0 + 256 * (0 + 256 * (0 + 256 * (0 + 256 * ((247 + d6) + 256 * ((246 +
        d7)))))))) := by rw [hat0, hR]; omega
    have hand : (a &&& 0x8080808080808080#64).toNat = 0 / 128 * 128 + 256 * (0 / 128 * 128 + 256 * (0 / 128 * 128 +
        256 * (0 / 128 * 128 + 256 * (0 / 128 * 128 + 256 * (0 / 128 * 128 + 256 * ((247 + d6) / 128 * 128 + 256 *
        ((246 + d7) / 128 * 128))))))) := by
      rw [BitVec.toNat_and, hat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : (9259542123273814144 : Nat) < 2 ^
          64)]
      exact and_M8 _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by
          omega)
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ushiftRight, hand, hat]
    simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  rcases (by omega : d7 ≠ 9 ∨ d7 = 9) with c7 | c7
  · have he : num8 d0 d1 d2 d3 d4 d5 d6 d7 + 1 = num8 0 0 0 0 0 0 0 (d7 + 1) := by unfold num8; omega
    rw [he, enc8_num8 0 0 0 0 0 0 0 (d7 + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by
        omega) (by omega)]
    have hat : a.toNat = 0 + 256 * (0 + 256 * (0 + 256 * (0 + 256 * (0 + 256 * (0 + 256 * (0 + 256 * ((247 +
        d7)))))))) := by rw [hat0, hR]; omega
    have hand : (a &&& 0x8080808080808080#64).toNat = 0 / 128 * 128 + 256 * (0 / 128 * 128 + 256 * (0 / 128 * 128 +
        256 * (0 / 128 * 128 + 256 * (0 / 128 * 128 + 256 * (0 / 128 * 128 + 256 * (0 / 128 * 128 + 256 * ((247 + d7)
        / 128 * 128))))))) := by
      rw [BitVec.toNat_and, hat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : (9259542123273814144 : Nat) < 2 ^
          64)]
      exact and_M8 _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by
          omega)
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ushiftRight, hand, hat]
    simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  exact absurd ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ hn

/-- **The carry block gives the word of `w + 1`**, for every `w` with `w + 1 < 10^8`. -/
theorem carryW_enc8_succ {w : Nat} (h2 : w + 1 < 10 ^ 8) : carryW (enc8 w) = enc8 (w + 1) := by
  have hw := digits_of w (by omega)
  have hn : ¬(w % 10 = 9 ∧ w / 10 % 10 = 9 ∧ w / 10 ^ 2 % 10 = 9 ∧ w / 10 ^ 3 % 10 = 9 ∧ w / 10 ^ 4 % 10 = 9 ∧
      w / 10 ^ 5 % 10 = 9 ∧ w / 10 ^ 6 % 10 = 9 ∧ w / 10 ^ 7 % 10 = 9) := by
    intro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
    have e := hw
    unfold num8 at e
    omega
  rw [hw]
  exact carry_num8 _ _ _ _ _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) hn

/-- The word the block compares with first (`99999999`, where it drops the prediction). -/
theorem enc8_top : enc8 99999999 = 0x3939393939393939#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [enc8_toNat]
  decide

end ConLecheX86.Hand.Prove.F1.PsLinesCarry
