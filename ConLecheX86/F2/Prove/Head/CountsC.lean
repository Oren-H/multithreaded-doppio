import ConLecheX86.F2.Models.Head.Counts
import ConLecheX86.F2.Prove.F7.StkView
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Heap.Words

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head

namespace ConLecheX86.F2.Prove.Head

theorem words64_append (xs ys : List (BitVec 64)) : ∀ a : BitVec 64,
    (a ↦₆₄* (xs ++ ys)) = (a ↦₆₄* xs) ∗ ((a + BitVec.ofNat 64 (8 * xs.length)) ↦₆₄* ys) := by
  induction xs with
  | nil => intro a; rw [List.nil_append, pointsToWords64_nil, emp_sepConj, List.length_nil, Nat.mul_zero, BitVec.add_zero]
  | cons x xs ih =>
    intro a
    rw [List.cons_append, pointsToWords64_cons, pointsToWords64_cons, ih, sepConj_assoc, List.length_cons,
      show a + 8#64 + BitVec.ofNat 64 (8 * xs.length) = a + BitVec.ofNat 64 (8 * (xs.length + 1)) by
        rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add_ofNat, Nat.mul_succ, Nat.add_comm]]

/-- One 64-bit word apart. -/
theorem words64_cell (a : BitVec 64) (vs : List (BitVec 64)) (j : Nat) (hj : j < vs.length) :
    (a ↦₆₄* vs) = ((a + BitVec.ofNat 64 (8 * j)) ↦₆₄ vs.getD j 0#64) ∗
      ((a ↦₆₄* vs.take j) ∗ ((a + BitVec.ofNat 64 (8 * j) + 8#64) ↦₆₄* vs.drop (j + 1))) := by
  conv => lhs; rw [← List.take_append_drop j vs]
  rw [words64_append, List.drop_eq_getElem_cons hj, pointsToWords64_cons, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt hj), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  ac_rfl

/-- What stands beside the word `j` of the table. -/
def cntRest (a : BitVec 64) (vs : List (BitVec 64)) (j : Nat) : SepProp :=
  (a ↦₆₄* vs.take j) ∗ ((a + BitVec.ofNat 64 (8 * j) + 8#64) ↦₆₄* vs.drop (j + 1))

/-- **The table with a word's halves apart.** -/
theorem cnt_open (a : BitVec 64) (vs : List (BitVec 64)) (j : Nat) (hj : j < vs.length) :
    (a ↦₆₄* vs) = ((a + BitVec.ofNat 64 (8 * j)) ↦₃₂ (vs.getD j 0#64).extractLsb' 0 32) ∗
      (((a + BitVec.ofNat 64 (8 * j) + 4#64) ↦₃₂ (vs.getD j 0#64).extractLsb' 32 32) ∗ cntRest a vs j) := by
  rw [words64_cell a vs j hj, pointsTo64_halves, cntRest]
  ac_rfl

/-- **The same with another word there.** -/
theorem cnt_close (a : BitVec 64) (vs : List (BitVec 64)) (j : Nat) (hj : j < vs.length) (v : BitVec 64) :
    (a ↦₆₄* vs.set j v) = ((a + BitVec.ofNat 64 (8 * j)) ↦₃₂ v.extractLsb' 0 32) ∗
      (((a + BitVec.ofNat 64 (8 * j) + 4#64) ↦₃₂ v.extractLsb' 32 32) ∗ cntRest a vs j) := by
  have hj' : j < (vs.set j v).length := by rw [List.length_set]; exact hj
  rw [cnt_open a (vs.set j v) j hj']
  have e1 : (vs.set j v).getD j 0#64 = v := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hj]; rfl
  have e2 : cntRest a (vs.set j v) j = cntRest a vs j := by
    unfold cntRest
    rw [List.take_set_of_le (Nat.le_refl j), List.drop_set_of_lt (Nat.lt_succ_self j)]
  rw [e1, e2]

/-- The word of a constant that has been entered `n` times, in halves. -/
theorem cntW_nat {c n : Nat} (hc : c < 4294967296) (hn : n < 4294967296) : (cntW c n).toNat = n * 4294967296 + c := by
  rw [cntW, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem cntW_lo {c n : Nat} (hc : c < 4294967296) (hn : n < 4294967296) : (cntW c n).extractLsb' 0 32 = BitVec.ofNat 32 c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, cntW_nat hc hn, BitVec.toNat_ofNat]
  rw [show (2 ^ 32 : Nat) = 4294967296 from by decide, Nat.mul_comm, Nat.mul_add_mod]

theorem cntW_hi {c n : Nat} (hc : c < 4294967296) (hn : n < 4294967296) : (cntW c n).extractLsb' 32 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, cntW_nat hc hn, BitVec.toNat_ofNat]
  rw [show (2 ^ 32 : Nat) = 4294967296 from by decide, Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hc, Nat.add_zero]

/-! ## The model's question by the half words -/

section Model

variable {σ : RState} {c : Handle}

theorem half_lo (w : BitVec 64) : (w.extractLsb' 0 32).toNat = w.toNat % 2 ^ 32 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

theorem half_hi (w : BitVec 64) : (w.extractLsb' 32 32).toNat = w.toNat / 2 ^ 32 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; have := w.isLt; omega

/-- The state with `c`'s word written. -/
def cntPut (σ : RState) (c n : Nat) : RState := { σ with hm := { σ.hm with counts := σ.hm.counts.set (cntIx c) (cntW c n) } }

/-- Another constant's word, or none: the value is entered, the place taken. -/
theorem askRaw_new (h : ((σ.hm.counts.getD (cntIx c) 0#64).extractLsb' 0 32).toNat ≠ c) : askRawM c σ = .ok (true, cntPut σ c 1) := by
  rw [half_lo] at h
  unfold askRawM
  rw [runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl)]
  dsimp only
  rw [ite_eq_right h]; rfl

theorem askRaw_more (h : ((σ.hm.counts.getD (cntIx c) 0#64).extractLsb' 0 32).toNat = c)
    (h3 : ((σ.hm.counts.getD (cntIx c) 0#64).extractLsb' 32 32).toNat < 3) :
    askRawM c σ = .ok (true, cntPut σ c (((σ.hm.counts.getD (cntIx c) 0#64).extractLsb' 32 32).toNat + 1)) := by
  rw [half_lo] at h
  rw [half_hi] at h3 ⊢
  unfold askRawM
  rw [runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl)]
  dsimp only
  rw [ite_eq_left h, ite_eq_left h3]; rfl

theorem askRaw_copy (h : ((σ.hm.counts.getD (cntIx c) 0#64).extractLsb' 0 32).toNat = c)
    (h3 : ¬ ((σ.hm.counts.getD (cntIx c) 0#64).extractLsb' 32 32).toNat < 3) : askRawM c σ = .ok (false, σ) := by
  rw [half_lo] at h
  rw [half_hi] at h3
  unfold askRawM
  rw [runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl)]
  dsimp only
  rw [ite_eq_left h, ite_eq_right h3]; rfl

end Model

theorem and_65528 (z : Nat) : z &&& 65528 = 8 * (z / 8 % 8192) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show (65528 : Nat) = 2 ^ 3 * (2 ^ 13 - 1) from by decide, show 8 * (z / 8 % 8192) = 2 ^ 3 * (z / 2 ^ 3 % 2 ^ 13) from rfl,
    Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h3 : 3 ≤ i
  · rw [show i - 3 + 3 = i by omega]; simp [h3, Bool.and_comm]
  · simp [h3]

/-- **The place that the text computes**: the product with the factor, shifted by 13, its bits 3 to 15. -/
theorem cnt_place (r : BitVec 64) : ((r * 18446744072069020081#64) >>> 13 &&& 65528#64) = BitVec.ofNat 64 (8 * cntIx r.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (r * 18446744072069020081#64).toNat = r.toNat * 18446744072069020081 % 2 ^ 64 := by
    rw [BitVec.toNat_mul]; rfl
  have h2 : (65528#64 : BitVec 64).toNat = 65528 := rfl
  unfold cntIx
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, h1, h2, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, and_65528]
  generalize r.toNat * 18446744072069020081 % 2 ^ 64 = z
  rw [Nat.div_div_eq_div_mul, show (2 ^ 13 * 8 : Nat) = 2 ^ 16 from rfl]
  have : z / 2 ^ 16 % 8192 < 8192 := Nat.mod_lt _ (by decide)
  omega

end ConLecheX86.F2.Prove.Head
