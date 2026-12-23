import ConLecheX86.Prove.F7.SlcBytes

open Kraken.X64

namespace ConLecheX86.Prove.F7.Slc

/-! ## Nat bit fields -/

theorem nat_and_shl (n m k : Nat) : n &&& (m <<< k) = ((n >>> k) &&& m) <<< k := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h : k ≤ i
  · simp only [ge_iff_le, h, decide_true, Bool.true_and, Nat.add_sub_cancel' h]
  · simp only [ge_iff_le, h, decide_false, Bool.false_and, Bool.and_false]

/-- The mask of `m` bits starting at bit `k`. -/
theorem nat_and_field (n m k : Nat) : n &&& ((2 ^ m - 1) <<< k) = n / 2 ^ k % 2 ^ m * 2 ^ k := by
  rw [nat_and_shl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]

/-- An OR of disjoint fields is their sum. -/
theorem or_shl_mod (a b k w : Nat) (ha : a < 2 ^ k) (hb : b * 2 ^ k < 2 ^ w) :
    a ||| b <<< k % 2 ^ w = b * 2 ^ k + a := by
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hb, Nat.or_comm, ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq]

/-! ## A byte zero-extended to 32 bits, and its masks -/

theorem toNat_sw (x : BitVec 8) : (BitVec.setWidth 32 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (by decide))

theorem toNat_sw64 (x : BitVec 8) : (BitVec.setWidth 64 (BitVec.setWidth 32 x)).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, toNat_sw]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (by decide))

theorem toNat_and_sw (x : BitVec 8) (m : Nat) (hm : m < 2 ^ 32) :
    (BitVec.setWidth 32 x &&& BitVec.ofNat 32 m).toNat = x.toNat &&& m := by
  rw [BitVec.toNat_and, toNat_sw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]

theorem and63 (x : BitVec 8) : (BitVec.setWidth 32 x &&& 63#32).toNat = x.toNat % 64 := by
  rw [toNat_and_sw x 63 (by decide)]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 6

theorem and31 (x : BitVec 8) : (BitVec.setWidth 32 x &&& 31#32).toNat = x.toNat % 32 := by
  rw [toNat_and_sw x 31 (by decide)]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 5

theorem and15 (x : BitVec 8) : (BitVec.setWidth 32 x &&& 15#32).toNat = x.toNat % 16 := by
  rw [toNat_and_sw x 15 (by decide)]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4

theorem and7 (x : BitVec 8) : (BitVec.setWidth 32 x &&& 7#32).toNat = x.toNat % 8 := by
  rw [toNat_and_sw x 7 (by decide)]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 3

theorem and192 (x : BitVec 8) : (BitVec.setWidth 32 x &&& 192#32).toNat = x.toNat / 64 % 4 * 64 := by
  rw [toNat_and_sw x 192 (by decide)]
  exact nat_and_field x.toNat 2 6

theorem and224 (x : BitVec 8) : (BitVec.setWidth 32 x &&& 224#32).toNat = x.toNat / 32 % 8 * 32 := by
  rw [toNat_and_sw x 224 (by decide)]
  exact nat_and_field x.toNat 3 5

theorem and240 (x : BitVec 8) : (BitVec.setWidth 32 x &&& 240#32).toNat = x.toNat / 16 % 16 * 16 := by
  rw [toNat_and_sw x 240 (by decide)]
  exact nat_and_field x.toNat 4 4

theorem and248 (x : BitVec 8) : (BitVec.setWidth 32 x &&& 248#32).toNat = x.toNat / 8 % 32 * 8 := by
  rw [toNat_and_sw x 248 (by decide)]
  exact nat_and_field x.toNat 5 3

/-! ## The branch conditions as Nat facts -/

theorem lt_of_ult_true {x : BitVec 8} (h : (BitVec.setWidth 32 x).ult 128#32 = true) : x.toNat < 128 := by
  rw [BitVec.ult_eq_decide, toNat_sw, BitVec.toNat_ofNat] at h
  have := of_decide_eq_true h
  omega

theorem ge_of_ult_false {x : BitVec 8} (h : (BitVec.setWidth 32 x).ult 128#32 = false) : ¬ x.toNat < 128 := by
  rw [BitVec.ult_eq_decide, toNat_sw, BitVec.toNat_ofNat] at h
  have := of_decide_eq_false h
  omega

theorem p_ne_zero {p : Nat} (hp : p < 2 ^ 64) (h : (BitVec.ofNat 64 p == 0#64) = false) : p ≠ 0 := by
  rintro rfl
  revert h
  decide

theorem p_ge {p k : Nat} (hp : p < 2 ^ 64) (hk : k < 2 ^ 64)
    (h : (BitVec.ofNat 64 p).ult (BitVec.ofNat 64 k) = false) : k ≤ p := by
  rw [BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp,
    Nat.mod_eq_of_lt hk] at h
  have := of_decide_eq_false h
  omega

theorem cont_of {x : BitVec 8} (h : BitVec.setWidth 32 x &&& 192#32 = 128#32) : x.toNat / 64 % 4 = 2 := by
  have := congrArg BitVec.toNat h
  rw [and192, BitVec.toNat_ofNat] at this
  omega

theorem lead2_of {x : BitVec 8} (h : BitVec.setWidth 32 x &&& 224#32 = 192#32) : x.toNat / 32 % 8 = 6 := by
  have := congrArg BitVec.toNat h
  rw [and224, BitVec.toNat_ofNat] at this
  omega

theorem lead3_of {x : BitVec 8} (h : BitVec.setWidth 32 x &&& 240#32 = 224#32) : x.toNat / 16 % 16 = 14 := by
  have := congrArg BitVec.toNat h
  rw [and240, BitVec.toNat_ofNat] at this
  omega

theorem lead4_of {x : BitVec 8} (h : BitVec.setWidth 32 x &&& 248#32 = 240#32) : x.toNat / 8 % 32 = 30 := by
  have := congrArg BitVec.toNat h
  rw [and248, BitVec.toNat_ofNat] at this
  omega

theorem not_lead2_of {x : BitVec 8} (h : (BitVec.setWidth 32 x &&& 224#32 == 192#32) = false) :
    ¬ x.toNat / 32 % 8 = 6 := by
  intro hx
  have he : BitVec.setWidth 32 x &&& 224#32 = 192#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [and224, BitVec.toNat_ofNat]
    omega
  rw [he] at h
  revert h
  decide

theorem not_lead3_of {x : BitVec 8} (h : (BitVec.setWidth 32 x &&& 240#32 == 224#32) = false) :
    ¬ x.toNat / 16 % 16 = 14 := by
  intro hx
  have he : BitVec.setWidth 32 x &&& 240#32 = 224#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [and240, BitVec.toNat_ofNat]
    omega
  rw [he] at h
  revert h
  decide

/-! ## The computed values -/

theorem val_two (v1 v2 : BitVec 8) :
    (BitVec.setWidth 64
      (BitVec.setWidth 32 v1 &&& 63#32 ||| (BitVec.setWidth 32 v2 &&& 31#32) <<< 6)).toNat =
      v2.toNat % 32 * 64 + v1.toNat % 64 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_shiftLeft, and63, and31,
    or_shl_mod (v1.toNat % 64) (v2.toNat % 32) 6 32 (by omega) (by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]

theorem val_three (v1 v2 v3 : BitVec 8) :
    (BitVec.setWidth 64
      (BitVec.setWidth 32 v1 &&& 63#32 ||| (BitVec.setWidth 32 v2 &&& 63#32) <<< 6 |||
        (BitVec.setWidth 32 v3 &&& 15#32) <<< 12)).toNat =
      v3.toNat % 16 * 4096 + (v2.toNat % 64 * 64 + v1.toNat % 64) := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    BitVec.toNat_shiftLeft, and63, and63, and15,
    or_shl_mod (v1.toNat % 64) (v2.toNat % 64) 6 32 (by omega) (by omega),
    or_shl_mod (v2.toNat % 64 * 2 ^ 6 + v1.toNat % 64) (v3.toNat % 16) 12 32 (by omega) (by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]

theorem val_four (v1 v2 v3 v4 : BitVec 8) :
    (BitVec.setWidth 64
      (BitVec.setWidth 32 v1 &&& 63#32 ||| (BitVec.setWidth 32 v2 &&& 63#32) <<< 6 |||
        (BitVec.setWidth 32 v3 &&& 63#32) <<< 12 ||| (BitVec.setWidth 32 v4 &&& 7#32) <<< 18)).toNat =
      v4.toNat % 8 * 262144 + (v3.toNat % 64 * 4096 + (v2.toNat % 64 * 64 + v1.toNat % 64)) := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, and63, and63, and63, and7,
    or_shl_mod (v1.toNat % 64) (v2.toNat % 64) 6 32 (by omega) (by omega),
    or_shl_mod (v2.toNat % 64 * 2 ^ 6 + v1.toNat % 64) (v3.toNat % 64) 12 32 (by omega) (by omega),
    or_shl_mod (v3.toNat % 64 * 2 ^ 12 + (v2.toNat % 64 * 2 ^ 6 + v1.toNat % 64)) (v4.toNat % 8) 18 32
      (by omega) (by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]

/-! ## The four paths -/

theorem path_one {b : Nat → Nat} {p : Nat} {v1 : BitVec 8} (hp : p < 2 ^ 64)
    (hv1 : 1 ≤ p → v1.toNat = b (p - 1))
    (h0 : (BitVec.ofNat 64 p == 0#64) = false)
    (h1 : (BitVec.setWidth 32 v1).ult 128#32 = true) :
    decBack b p = some ((BitVec.setWidth 64 (BitVec.setWidth 32 v1)).toNat, 1) := by
  have hp0 := p_ne_zero hp h0
  have e1 := hv1 (by omega)
  have a1 := lt_of_ult_true h1
  rw [e1] at a1
  rw [decBack_one hp0 a1, toNat_sw64, e1]

theorem path_two {b : Nat → Nat} {p : Nat} {v1 v2 : BitVec 8} (hp : p < 2 ^ 64)
    (hv1 : 1 ≤ p → v1.toNat = b (p - 1))
    (hv2 : 2 ≤ p → v2.toNat = b (p - 2))
    (h0 : (BitVec.ofNat 64 p == 0#64) = false)
    (h1 : (BitVec.setWidth 32 v1).ult 128#32 = false)
    (h1c : BitVec.setWidth 32 v1 &&& 192#32 = 128#32)
    (h2p : (BitVec.ofNat 64 p).ult 2#64 = false)
    (h2 : BitVec.setWidth 32 v2 &&& 224#32 = 192#32) :
    decBack b p = some ((BitVec.setWidth 64
      (BitVec.setWidth 32 v1 &&& 63#32 ||| (BitVec.setWidth 32 v2 &&& 31#32) <<< 6)).toNat, 2) := by
  have hp2 : 2 ≤ p := p_ge hp (by decide) h2p
  have e1 := hv1 (by omega)
  have e2 := hv2 hp2
  have a1 := ge_of_ult_false h1
  have a1c := cont_of h1c
  have a2 := lead2_of h2
  rw [e1] at a1 a1c
  rw [e2] at a2
  rw [decBack_two hp2 a1 a1c a2, val_two, e1, e2]

theorem path_three {b : Nat → Nat} {p : Nat} {v1 v2 v3 : BitVec 8} (hp : p < 2 ^ 64)
    (hv1 : 1 ≤ p → v1.toNat = b (p - 1))
    (hv2 : 2 ≤ p → v2.toNat = b (p - 2)) (hv3 : 3 ≤ p → v3.toNat = b (p - 3))
    (h0 : (BitVec.ofNat 64 p == 0#64) = false)
    (h1 : (BitVec.setWidth 32 v1).ult 128#32 = false)
    (h1c : BitVec.setWidth 32 v1 &&& 192#32 = 128#32)
    (h2p : (BitVec.ofNat 64 p).ult 2#64 = false)
    (h2 : (BitVec.setWidth 32 v2 &&& 224#32 == 192#32) = false)
    (h2c : BitVec.setWidth 32 v2 &&& 192#32 = 128#32)
    (h3p : (BitVec.ofNat 64 p).ult 3#64 = false)
    (h3 : BitVec.setWidth 32 v3 &&& 240#32 = 224#32) :
    decBack b p = some ((BitVec.setWidth 64
      (BitVec.setWidth 32 v1 &&& 63#32 ||| (BitVec.setWidth 32 v2 &&& 63#32) <<< 6 |||
        (BitVec.setWidth 32 v3 &&& 15#32) <<< 12)).toNat, 3) := by
  have hp3 : 3 ≤ p := p_ge hp (by decide) h3p
  have e1 := hv1 (by omega)
  have e2 := hv2 (by omega)
  have e3 := hv3 hp3
  have a1 := ge_of_ult_false h1
  have a1c := cont_of h1c
  have a2 := not_lead2_of h2
  have a2c := cont_of h2c
  have a3 := lead3_of h3
  rw [e1] at a1 a1c
  rw [e2] at a2 a2c
  rw [e3] at a3
  rw [decBack_three hp3 a1 a1c a2 a2c a3, val_three, e1, e2, e3]

theorem path_four {b : Nat → Nat} {p : Nat} {v1 v2 v3 v4 : BitVec 8} (hp : p < 2 ^ 64)
    (hv1 : 1 ≤ p → v1.toNat = b (p - 1))
    (hv2 : 2 ≤ p → v2.toNat = b (p - 2)) (hv3 : 3 ≤ p → v3.toNat = b (p - 3))
    (hv4 : 4 ≤ p → v4.toNat = b (p - 4))
    (h0 : (BitVec.ofNat 64 p == 0#64) = false)
    (h1 : (BitVec.setWidth 32 v1).ult 128#32 = false)
    (h1c : BitVec.setWidth 32 v1 &&& 192#32 = 128#32)
    (h2p : (BitVec.ofNat 64 p).ult 2#64 = false)
    (h2 : (BitVec.setWidth 32 v2 &&& 224#32 == 192#32) = false)
    (h2c : BitVec.setWidth 32 v2 &&& 192#32 = 128#32)
    (h3p : (BitVec.ofNat 64 p).ult 3#64 = false)
    (h3 : (BitVec.setWidth 32 v3 &&& 240#32 == 224#32) = false)
    (h3c : BitVec.setWidth 32 v3 &&& 192#32 = 128#32)
    (h4p : (BitVec.ofNat 64 p).ult 4#64 = false)
    (h4 : BitVec.setWidth 32 v4 &&& 248#32 = 240#32) :
    decBack b p = some ((BitVec.setWidth 64
      (BitVec.setWidth 32 v1 &&& 63#32 ||| (BitVec.setWidth 32 v2 &&& 63#32) <<< 6 |||
        (BitVec.setWidth 32 v3 &&& 63#32) <<< 12 ||| (BitVec.setWidth 32 v4 &&& 7#32) <<< 18)).toNat, 4) := by
  have hp4 : 4 ≤ p := p_ge hp (by decide) h4p
  have e1 := hv1 (by omega)
  have e2 := hv2 (by omega)
  have e3 := hv3 (by omega)
  have e4 := hv4 hp4
  have a1 := ge_of_ult_false h1
  have a1c := cont_of h1c
  have a2 := not_lead2_of h2
  have a2c := cont_of h2c
  have a3 := not_lead3_of h3
  have a3c := cont_of h3c
  have a4 := lead4_of h4
  rw [e1] at a1 a1c
  rw [e2] at a2 a2c
  rw [e3] at a3 a3c
  rw [e4] at a4
  rw [decBack_four hp4 a1 a1c a2 a2c a3 a3c a4, val_four, e1, e2, e3, e4]

end ConLecheX86.Prove.F7.Slc
