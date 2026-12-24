import ConLecheX86.Pilot.Words
import ConLecheX86.Prove.Nat.Limbs
import X86WP.Rules.Int2
import ConLecheX86.Pilot.NatAdd
import ConLecheX86.Isa.Carry
import ConLecheX86.Isa.Flags

open Kraken.X64

namespace ConLecheX86.Prove.Nat

open ConLecheX86.Limbs

/-! ## A number held in a fixed number of words -/

/-- The `n` words of `v` (mod `2^(64 n)`), least significant first. -/
def wordsOf : Nat → Nat → List (BitVec 64)
  | 0, _ => []
  | n + 1, v => BitVec.ofNat 64 v :: wordsOf n (v / 2 ^ 64)

theorem wordsOf_length (n v : Nat) : (wordsOf n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp only [wordsOf, List.length_cons, ih]

theorem natOfWords_wordsOf (n v : Nat) : natOfWords (wordsOf n v) = v % 2 ^ (64 * n) := by
  induction n generalizing v with
  | zero => simp only [wordsOf, natOfWords_nil, Nat.mul_zero, Nat.pow_zero, Nat.mod_one]
  | succ n ih =>
    rw [wordsOf, natOfWords_cons, ih, BitVec.toNat_ofNat, Nat.mul_succ, Nat.pow_add,
      Nat.mul_comm (2 ^ (64 * n)) (2 ^ 64), Nat.mod_mul]

theorem natOfWords_wordsOf_of_lt {n v : Nat} (h : v < 2 ^ (64 * n)) : natOfWords (wordsOf n v) = v := by
  rw [natOfWords_wordsOf, Nat.mod_eq_of_lt h]

/-! ## Lists of words: a prefix, a middle, a rest -/

/-- The prefix of a buffer, one word shorter. -/
theorem take_succ_append (q W R : List (BitVec 64)) {i : Nat} (hi : i < q.length) :
    q.take (i + 1) ++ W ++ R = q.take i ++ (q.getD i 0#64 :: (W ++ R)) := by
  have hg : q.getD i 0#64 = q[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [List.take_add_one, List.getElem?_eq_getElem hi, hg, Option.toList_some]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-! ## Path W: one-word divisor, from the top word down -/

/-- The quotient digit fits a word: the running remainder is below the divisor. -/
theorem divw_digit_lt {r d : Nat} (w : BitVec 64) (hr : r < d) : (r * 2 ^ 64 + w.toNat) / d < 2 ^ 64 := by
  have hd : 0 < d := by omega
  have hw := w.isLt
  rw [Nat.div_lt_iff_lt_mul hd]
  have h := Nat.mul_le_mul_right (2 ^ 64) (Nat.succ_le_of_lt hr)
  rw [Nat.succ_mul] at h
  omega

/-- The number `a + 2^64 X` split at a divisor `d`: the quotient digit part and the rest. -/
theorem divw_split_eq (X x d : Nat) :
    x + 2 ^ 64 * X = (X % d * 2 ^ 64 + x) + d * (2 ^ 64 * (X / d)) := by
  have hX := Nat.div_add_mod X d
  conv => lhs; rw [← hX]
  generalize X / d = q
  generalize X % d = r
  grind

/-- One step of path W at word `i` (from `i + 1` down to `i`): the quotient words gain the digit in front. -/
theorem divw_step (a : List (BitVec 64)) {d i : Nat} (hd : 0 < d) (hi : i < a.length) :
    wordsOf (a.length - i) (natOfWords (a.drop i) / d) =
      BitVec.ofNat 64 ((natOfWords (a.drop (i + 1)) % d * 2 ^ 64 + (a.getD i 0#64).toNat) / d) ::
        wordsOf (a.length - (i + 1)) (natOfWords (a.drop (i + 1)) / d) := by
  have hl : a.length - i = (a.length - (i + 1)) + 1 := by omega
  rw [hl, wordsOf, natOfWords_drop_succ a i hi]
  generalize natOfWords (a.drop (i + 1)) = X
  have hdig := divw_digit_lt (a.getD i 0#64) (Nat.mod_lt X hd)
  have ha := (a.getD i 0#64).isLt
  generalize (a.getD i 0#64).toNat = x at ha hdig ⊢
  rw [divw_split_eq X x d, Nat.add_mul_div_left _ _ hd]
  generalize hD : (X % d * 2 ^ 64 + x) / d = D at hdig ⊢
  congr 1
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  · congr 1
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hdig, Nat.zero_add]

/-- One step of path W at word `i`: the running remainder. -/
theorem divw_rem (a : List (BitVec 64)) {d i : Nat} (hi : i < a.length) :
    natOfWords (a.drop i) % d = (natOfWords (a.drop (i + 1)) % d * 2 ^ 64 + (a.getD i 0#64).toNat) % d := by
  rw [natOfWords_drop_succ a i hi, divw_split_eq, Nat.add_mul_mod_self_left]

/-- The end of path W: the whole quotient fits `la` words. -/
theorem divw_end (a : List (BitVec 64)) {d : Nat} (hd : 0 < d) :
    natOfWords (wordsOf a.length (natOfWords a / d)) = natOfWords a / d := by
  apply natOfWords_wordsOf_of_lt
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (natOfWords_lt a)

/-! ## Path L: restoring division, one bit `t` per iteration (`T = t + 1` bits of `a` above `t` are done) -/

/-! ### The doubling chain `R = 2 R + β` over `lb + 1` words (`adcq %rax, %rax` with the carry mask) -/

/-! ### The comparison from the top word -/

/-- A list of `lb + 1` words reads as its first `lb` words and its top word. -/
theorem natOfWords_top (R : List (BitVec 64)) {n : Nat} (hR : R.length = n + 1) :
    natOfWords R = natOfWords (R.take n) + 2 ^ (64 * n) * (R.getD n 0#64).toNat := by
  rw [← natOfWords_take_succ, natOfWords_take_of_le R (by omega)]

/-! ### The borrow chain `R = R - B` over `lb` words, then the top word -/

/-! ## Machine words and flags -/

/-- The carry register: 0 or all ones. -/
def mask (c : Bool) : BitVec 64 := if c then BitVec.allOnes 64 else 0#64

theorem mask_ne (c : Bool) : (mask c != 0#64) = c := by
  cases c <;> decide

/-- `sbbq %r, %r`: the mask of the carry. -/
theorem sbb_self' (v : BitVec 64) (c : Bool) : v - v - BitVec.ofNat 64 c.toNat = mask c := by
  apply BitVec.eq_of_toNat_eq
  have hv := v.isLt
  cases c <;> simp [mask] <;> omega

end ConLecheX86.Prove.Nat
