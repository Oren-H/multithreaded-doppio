/-!
# Facts about bits

`bv_decide` would prove all of these, but with one axiom each that trusts the compiler. The proofs here are checked by
Lean's kernel alone.
-/

namespace X86Arm

theorem ones_bit {n : Nat} (k i : Nat) : (BitVec.ofNat n (2 ^ k - 1)).getLsbD i = (decide (i < n) && decide (i < k)) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]

theorem m8 (i : Nat) : (0xff#64).getLsbD i = decide (i < 8) := (ones_bit 8 i).trans (by grind)
theorem m16 (i : Nat) : (0xffff#64).getLsbD i = decide (i < 16) := (ones_bit 16 i).trans (by grind)
theorem m8' (i : Nat) : (0xff#32).getLsbD i = decide (i < 8) := (ones_bit 8 i).trans (by grind)
theorem m16' (i : Nat) : (0xffff#32).getLsbD i = decide (i < 16) := (ones_bit 16 i).trans (by grind)

/-- An equation of bit operations with masks, bit by bit. -/
macro "bits" : tactic => `(tactic|
  (apply BitVec.eq_of_getLsbD_eq; intro i hi
   simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    m8, m16, m8', m16']
   <;> grind))

theorem all64 {P : Nat → Prop} (h : ∀ i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
    30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56,
    57, 58, 59, 60, 61, 62, 63], P i) : ∀ i, i < 64 → P i :=
  fun i hi => h i (List.mem_range.mpr hi :)

/-- An equation of bit operations with constants, for each of the at most 64 bits. -/
macro "each_bit" : tactic => `(tactic|
  (apply BitVec.eq_of_getLsbD_eq; intro i hi
   simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
   have hj := Nat.lt_of_lt_of_le hi (show _ ≤ 64 by decide)
   revert hi
   revert i hj
   apply all64
   simp))

theorem beq_nat {n : Nat} (x y : BitVec n) : (x == y) = decide (x.toNat = y.toNat) := by
  rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]

theorem up8 (X : BitVec 64) : (((X.setWidth 32 <<< 24).setWidth 64).setWidth 32).toNat = 2 ^ 24 * (X.setWidth 8).toNat := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem up16 (X : BitVec 64) : (((X.setWidth 32 <<< 16).setWidth 64).setWidth 32).toNat = 2 ^ 16 * (X.setWidth 16).toNat := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem top_msb {n k : Nat} (h : n = 8 ∧ k = 24 ∨ n = 16 ∧ k = 16) {A : BitVec 32} {a : BitVec n} (hA : A.toNat = 2 ^ k * a.toNat) : A.msb = a.msb := by
  have h1 := a.isLt
  rw [BitVec.msb_eq_decide, BitVec.msb_eq_decide, decide_eq_decide, hA]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

theorem top_sub {n k : Nat} (h : n = 8 ∧ k = 24 ∨ n = 16 ∧ k = 16) {A B : BitVec 32} {a b : BitVec n} (hA : A.toNat = 2 ^ k * a.toNat)
   (hB : B.toNat = 2 ^ k * b.toNat) : (A - B).toNat = 2 ^ k * (a - b).toNat := by
  have h1 := a.isLt
  have h2 := b.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_sub, hA, hB]
  generalize a.toNat = a at *
  generalize b.toNat = b at *
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

theorem top_add {n k : Nat} (h : n = 8 ∧ k = 24 ∨ n = 16 ∧ k = 16) {A B : BitVec 32} {a b : BitVec n} (hA : A.toNat = 2 ^ k * a.toNat)
   (hB : B.toNat = 2 ^ k * b.toNat) : (A + B).toNat = 2 ^ k * (a + b).toNat := by
  have h1 := a.isLt
  have h2 := b.isLt
  rw [BitVec.toNat_add, BitVec.toNat_add, hA, hB]
  generalize a.toNat = a at *
  generalize b.toNat = b at *
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

theorem top_beq {n k : Nat} {A : BitVec 32} {a : BitVec n} (hA : A.toNat = 2 ^ k * a.toNat) : (A == 0#32) = (a == 0#n) := by
  rw [beq_nat, beq_nat, decide_eq_decide, hA]
  have := Nat.two_pow_pos k
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_eq_zero]
  omega

theorem top_ult {n k : Nat} {A B : BitVec 32} {a b : BitVec n} (hA : A.toNat = 2 ^ k * a.toNat)
   (hB : B.toNat = 2 ^ k * b.toNat) : A.ult B = a.ult b := by
  simp only [BitVec.ult, decide_eq_decide, hA, hB]
  exact Nat.mul_lt_mul_left (Nat.two_pow_pos k)

/-- The flags of a comparison of two 8- or 16-bit numbers at the top of 32 bits. -/
theorem top_subs {n k : Nat} (h : n = 8 ∧ k = 24 ∨ n = 16 ∧ k = 16) {A B : BitVec 32} {a b : BitVec n} (hA : A.toNat = 2 ^ k * a.toNat)
   (hB : B.toNat = 2 ^ k * b.toNat) : (A - B).msb = (a - b).msb ∧ (A - B == 0#32) = (a - b == 0#n) ∧
     (!A.ult B) = (!a.ult b) ∧ A.ssubOverflow B = a.ssubOverflow b := by
  have hs := top_sub h hA hB
  refine ⟨top_msb h hs, top_beq hs, by rw [top_ult hA hB], ?_⟩
  rw [BitVec.ssubOverflow_eq, BitVec.ssubOverflow_eq, top_msb h hs, top_msb h hA, top_msb h hB]

theorem top_adds {n k : Nat} (h : n = 8 ∧ k = 24 ∨ n = 16 ∧ k = 16) {A B : BitVec 32} {a b : BitVec n} (hA : A.toNat = 2 ^ k * a.toNat)
   (hB : B.toNat = 2 ^ k * b.toNat) : (A + B).msb = (a + b).msb ∧ (A + B == 0#32) = (a + b == 0#n) ∧
     A.uaddOverflow B = a.uaddOverflow b ∧ A.saddOverflow B = a.saddOverflow b := by
  have hs := top_add h hA hB
  refine ⟨top_msb h hs, top_beq hs, ?_, ?_⟩
  · simp only [BitVec.uaddOverflow, ge_iff_le, decide_eq_decide, hA, hB]
    generalize a.toNat = a at *
    generalize b.toNat = b at *
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · rw [BitVec.saddOverflow_eq, BitVec.saddOverflow_eq, top_msb h hs, top_msb h hA, top_msb h hB]

theorem subs_zero {n : Nat} (x : BitVec n) : (x - 0#n).msb = x.msb ∧ (x - 0#n == 0#n) = (x == 0#n) ∧
    (!x.ult 0#n) = true ∧ x.ssubOverflow 0#n = false := by
  refine ⟨by simp, by simp, by simp [BitVec.ult], ?_⟩
  rw [BitVec.ssubOverflow_eq]; simp

macro "eqlin" : tactic => `(tactic|
  (apply BitVec.eq_of_toNat_eq
   simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod, Nat.reduceSub, Nat.zero_mod]
   <;> omega))

theorem low_add (X Y : BitVec 64) (n : Nat) (h : n ≤ 32) :
    ((X.setWidth 32 + Y.setWidth 32).setWidth 64).setWidth n = X.setWidth n + Y.setWidth n := by
  rw [← BitVec.setWidth_add _ _ (by omega), BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_setWidth_of_le _ (by omega),
     BitVec.setWidth_add _ _ (by omega)]

theorem low_sub8 (X Y : BitVec 64) :
    ((X.setWidth 32 - Y.setWidth 32).setWidth 64).setWidth 8 = X.setWidth 8 - Y.setWidth 8 := by eqlin

theorem low_sub16 (X Y : BitVec 64) :
    ((X.setWidth 32 - Y.setWidth 32).setWidth 64).setWidth 16 = X.setWidth 16 - Y.setWidth 16 := by eqlin

theorem sub_one_add_one (V : BitVec 64) : V + (0#64 - 1#64) + 1#64 = V := by
  rw [BitVec.add_assoc, show (0#64 - 1#64) + 1#64 = 0#64 by decide, BitVec.add_zero]

theorem split12 (x : BitVec 64) : (x &&& ~~~0xfff#64) + (x &&& 0xfff#64) = x := by
  rw [BitVec.add_eq_or_of_and_eq_zero]
  · rw [← BitVec.and_or_distrib_left, show ~~~0xfff#64 ||| 0xfff#64 = BitVec.allOnes 64 by decide, BitVec.and_allOnes]
  · rw [show (x &&& ~~~0xfff#64) &&& (x &&& 0xfff#64) = x &&& (~~~0xfff#64 &&& 0xfff#64) by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and]
      cases x.getLsbD i <;> simp, show ~~~0xfff#64 &&& 0xfff#64 = 0#64 by decide, BitVec.and_zero]

theorem low12 {v : BitVec 64} (h : v.toNat < 4096) : (v.setWidth 12).setWidth 64 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]; omega

theorem low24 {v : BitVec 64} (h : v.toNat < 2 ^ 24) :
    ((v >>> 12).setWidth 12).setWidth 64 <<< 12 + (v.setWidth 12).setWidth 64 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega

theorem sext9 {d : BitVec 64} (h1 : -256 ≤ d.toInt) (h2 : d.toInt < 256) : (d.setWidth 9).signExtend 64 = d := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]
  rw [BitVec.toInt_eq_toNat_cond] at *
  have := d.isLt
  split at h1 <;> rename_i h0 <;> simp only [h0, if_true, if_false] at h2 <;> split <;> omega

/-! ## Values as four parts of 16 bits -/

def part (v : BitVec 64) (k : Fin 4) : BitVec 16 := v.extractLsb' (16 * k.val) 16

theorem ext_part {x v : BitVec 64} (h : ∀ k, part x k = part v k) : x = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (BitVec.getLsbD · (i % 16)) (h ⟨i / 16, by omega⟩)
  simpa [part, BitVec.getLsbD_extractLsb', Nat.div_add_mod, Nat.mod_lt] using this

theorem part_movz (i : BitVec 16) (k j : Fin 4) :
    part (i.setWidth 64 <<< (16 * k.val)) j = if j = k then i else 0#16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro n hn
  split <;> simp only [part, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth] <;> grind

theorem part_not (x : BitVec 64) (j : Fin 4) : part (~~~x) j = ~~~part x j := by
  apply BitVec.eq_of_getLsbD_eq
  intro n hn
  simp only [part, BitVec.getLsbD_extractLsb', BitVec.getLsbD_not]; grind

theorem part_movk (x : BitVec 64) (i : BitVec 16) (k j : Fin 4) :
    part ((x &&& ~~~(0xffff#64 <<< (16 * k.val))) ||| (i.setWidth 64 <<< (16 * k.val))) j =
      if j = k then i else part x j := by
  apply BitVec.eq_of_getLsbD_eq
  intro n hn
  split <;> simp only [part, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, m16] <;> grind

end X86Arm
