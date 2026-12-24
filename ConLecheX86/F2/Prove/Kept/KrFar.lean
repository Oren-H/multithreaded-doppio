namespace ConLecheX86.F2.Prove.Kept.KrFar

/-- The factor: `-1640531535` as a word of 64 bits. -/
def K : Nat := 18446744072069020081

/-- What the text has in `rdx` in round `k`. -/
@[irreducible] def mulK (h k : Nat) : Nat := h * K ^ k % 2 ^ 64

/-- The group of round `k`, by its number. -/
@[irreducible] def grp (m h k : Nat) : Nat := mulK h k / 2 ^ 17 % 2 ^ (m + 3) / 128

/-- **The place of step `i`.** -/
def farAt (m h i : Nat) : Nat := if i < 1024 then 16 * grp m h (i / 16 + 1) + i % 16 else (16 * grp m h 64 + 16 + (i - 1024)) % 2 ^ m

theorem mulK_succ (h k : Nat) : mulK h (k + 1) = mulK h k * K % 2 ^ 64 := by
  unfold mulK
  rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mod_mul_mod]

theorem mulK_lt (h k : Nat) : mulK h k < 2 ^ 64 := by unfold mulK; exact Nat.mod_lt _ (Nat.two_pow_pos 64)

theorem grp_lt {m : Nat} (hm : 4 ≤ m) (h k : Nat) : 16 * grp m h k + 16 ≤ 2 ^ m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 4 := ⟨m - 4, by omega⟩
  unfold grp
  have h1 : mulK h k / 2 ^ 17 % 2 ^ (j + 4 + 3) < 2 ^ (j + 4 + 3) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have e : 2 ^ (j + 4 + 3) = 128 * 2 ^ j := by rw [show j + 4 + 3 = 7 + j by omega, Nat.pow_add]
  have e2 : 2 ^ (j + 4) = 16 * 2 ^ j := by rw [show j + 4 = 4 + j by omega, Nat.pow_add]
  rw [e] at h1 ⊢
  have h2 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).mpr (by rw [Nat.mul_comm (2 ^ j)]; exact h1 : mulK h k / 2 ^ 17 % (128 * 2 ^ j) < 2 ^ j * 128)
  omega

/-- **Every step looks at a place of the table.** -/
theorem far_lt {m : Nat} (hm : 4 ≤ m) (h i : Nat) : farAt m h i < 2 ^ m := by
  unfold farAt
  split
  · have := grp_lt hm h (i / 16 + 1); omega
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- **Every place of the table comes.** -/
theorem far_meets (m h : Nat) {p : Nat} (hp : p < 2 ^ m) : ∃ i, farAt m h i = p := by
  have hc : 0 < 2 ^ m := Nat.two_pow_pos _
  obtain ⟨s, hs⟩ : ∃ s, s = 16 * grp m h 64 + 16 := ⟨_, rfl⟩
  refine ⟨1024 + (p + 2 ^ m - s % 2 ^ m) % 2 ^ m, ?_⟩
  unfold farAt
  rw [ite_eq_right (by omega), ← hs, Nat.add_sub_cancel_left]
  have h1 := Nat.mod_lt s hc
  rw [Nat.add_mod, Nat.mod_mod]
  by_cases h2 : p < s % 2 ^ m
  · rw [Nat.mod_eq_of_lt (by omega : p + 2 ^ m - s % 2 ^ m < 2 ^ m), show s % 2 ^ m + (p + 2 ^ m - s % 2 ^ m) = p + 2 ^ m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hp]
  · rw [show p + 2 ^ m - s % 2 ^ m = (p - s % 2 ^ m) + 2 ^ m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : p - s % 2 ^ m < 2 ^ m),
      show s % 2 ^ m + (p - s % 2 ^ m) = p by omega, Nat.mod_eq_of_lt hp]

/-! ## The steps -/

/-- Inside a group the next step is the next place. -/
theorem far_next {m h i : Nat} (hi : i < 1024) (h16 : i % 16 ≠ 15) : farAt m h (i + 1) = farAt m h i + 1 := by
  unfold farAt
  rw [ite_eq_left hi, ite_eq_left (by omega), show (i + 1) / 16 = i / 16 by omega, show (i + 1) % 16 = i % 16 + 1 by omega]; omega

/-- A round begins at its group's first place. -/
theorem far_group {m h k : Nat} (hk : k < 64) : farAt m h (16 * k) = 16 * grp m h (k + 1) := by
  unfold farAt
  rw [ite_eq_left (by omega), show 16 * k / 16 = k by omega, show 16 * k % 16 = 0 by omega, Nat.add_zero]

/-- In the ring. -/
theorem far_ring {m h i : Nat} (hi : 1024 ≤ i) : farAt m h (i + 1) = (farAt m h i + 1) % 2 ^ m := by
  unfold farAt
  rw [ite_eq_right (by omega), ite_eq_right (by omega), show i + 1 - 1024 = (i - 1024) + 1 by omega, ← Nat.add_assoc]
  generalize 16 * grp m h 64 + 16 + (i - 1024) = a
  rw [Nat.mod_add_mod]

theorem far_ring0 (m h : Nat) : farAt m h 1024 = (16 * grp m h 64 + 16) % 2 ^ m := by
  unfold farAt; rw [ite_eq_right (Nat.lt_irrefl _), Nat.sub_self, Nat.add_zero]

/-! ## The machine's words -/

theorem and_mask (m v : Nat) : v &&& (2 ^ m - 1) * 8 = v / 8 % 2 ^ m * 8 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (8 : Nat) = 2 ^ 3 from rfl, Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow]
  by_cases h : 3 ≤ i
  · rw [show i - 3 + 3 = i by omega]; simp [h, Bool.and_comm]
  · simp [h]

theorem and_align (v : Nat) (hv : v < 2 ^ 64) : v &&& (2 ^ 64 - 128) = v / 128 * 128 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (2 ^ 64 - 128 : Nat) = (2 ^ 57 - 1) * 2 ^ 7 by decide, show v / 128 * 128 = v / 2 ^ 7 * 2 ^ 7 from rfl, Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h : 7 ≤ i
  · rw [show i - 7 + 7 = i by omega]
    by_cases h2 : i < 64
    · simp [h, show i - 7 < 57 by omega]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))]; simp
  · simp [h]

/-- In a group a step's low four bits are the place's. -/
theorem far_mod {m h i : Nat} (hi : i < 1024) : farAt m h i % 16 = i % 16 := by unfold farAt; rw [if_pos hi]; omega

/-- The last place of the last group. -/
theorem far_last {m h i : Nat} (hi : i = 1023) : farAt m h i + 1 = 16 * grp m h 64 + 16 := by subst hi; unfold farAt; rw [if_pos (by decide)]

/-- **A round's first place, as the text makes it**: the product's bits from 17 on, cut by the table's mask and to a group's start. -/
theorem grp_word {m : Nat} {x mask : BitVec 64} {h k : Nat} (hx : x.toNat = mulK h k) (hmask : mask.toNat = (2 ^ m - 1) * 8) :
    (x >>> 17 &&& mask &&& 18446744073709551488#64).toNat = 8 * (16 * grp m h k) := by
  rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_ushiftRight, hx, hmask, Nat.shiftRight_eq_div_pow, and_mask]
  have h1 : mulK h k / 2 ^ 17 / 8 % 2 ^ m * 8 < 2 ^ 64 := by
    have := mulK_lt h k
    have h2 := Nat.mod_le (mulK h k / 2 ^ 17 / 8) (2 ^ m)
    omega
  rw [show (18446744073709551488#64).toNat = 2 ^ 64 - 128 from rfl, and_align _ h1]
  unfold grp
  generalize mulK h k / 2 ^ 17 = a
  have e : a % 2 ^ (m + 3) / 8 = a / 8 % 2 ^ m := by
    rw [Nat.pow_add, Nat.mul_comm, show (2 : Nat) ^ 3 = 8 from rfl, Nat.mod_mul_right_div_self]
  rw [← e]
  omega

/-- **The ring's place, as the text makes it.** -/
theorem ring_word {m : Nat} {x mask : BitVec 64} {a : Nat} (hx : x.toNat = 8 * a) (hmask : mask.toNat = (2 ^ m - 1) * 8) : (x &&& mask).toNat = 8 * (a % 2 ^ m) := by
  rw [BitVec.toNat_and, hx, hmask, and_mask, Nat.mul_div_cancel_left _ (by decide)]; omega

end ConLecheX86.F2.Prove.Kept.KrFar
