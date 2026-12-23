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

/-- The value of a list after one word is replaced. -/
theorem natOfWords_set (Q : List (BitVec 64)) {w : Nat} (hw : w < Q.length) (v : BitVec 64) :
    natOfWords (Q.set w v) + (Q.getD w 0#64).toNat * 2 ^ (64 * w) =
      natOfWords Q + v.toNat * 2 ^ (64 * w) := by
  induction Q generalizing w with
  | nil => simp at hw
  | cons x Q ih =>
    cases w with
    | zero =>
      simp only [List.set_cons_zero, natOfWords_cons, List.getD_cons_zero, Nat.mul_zero, Nat.pow_zero,
        Nat.mul_one]
      omega
    | succ w =>
      simp only [List.set_cons_succ, natOfWords_cons, List.getD_cons_succ]
      have h := ih (w := w) (by simp only [List.length_cons] at hw; omega)
      rw [Nat.mul_succ, Nat.pow_add]
      generalize natOfWords (Q.set w v) = S at h ⊢
      generalize (Q.getD w 0#64).toNat = g at h ⊢
      generalize natOfWords Q = N at h ⊢
      generalize 2 ^ (64 * w) = P at h ⊢
      grind

/-- Bit `64 w + k` of a number held in words is bit `k` of word `w`. -/
theorem testBit_natOfWords (Q : List (BitVec 64)) (w : Nat) {k : Nat} (hk : k < 64) :
    (natOfWords Q).testBit (64 * w + k) = (Q.getD w 0#64).getLsbD k := by
  induction Q generalizing w with
  | nil => simp
  | cons x Q ih =>
    rw [natOfWords_cons, Nat.add_comm, Nat.testBit_two_pow_mul_add _ x.isLt]
    cases w with
    | zero => simp [hk, BitVec.testBit_toNat]
    | succ w =>
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), List.getD_cons_succ, show 64 * (w + 1) + k - 64 = 64 * w + k by omega, ih]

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

/-- The quotient buffer's value at the bit loop's head with `T` bits left: the quotient of the bits above `T`,
shifted back, and the bits below `T` of `a` still in place. -/
def qv (A B T : Nat) : Nat := A / 2 ^ T / B * 2 ^ T + A % 2 ^ T

/-- The remainder buffer's value at the bit loop's head with `T` bits left. -/
def rv (A B T : Nat) : Nat := A / 2 ^ T % B

/-- The quotient buffer after bit `t` was taken out of it (the `xorq`). -/
def qc (A B t : Nat) : Nat := A / 2 ^ (t + 1) / B * 2 ^ (t + 1) + A % 2 ^ t

/-- The doubled remainder with bit `t` of `a` brought in. -/
def r2 (A B t : Nat) : Nat := 2 * rv A B (t + 1) + (A.testBit t).toNat

/-- The bits of `A` from `t` up: twice those from `t + 1` up, and bit `t`. -/
theorem div_two_pow_succ (A t : Nat) : A / 2 ^ t = 2 * (A / 2 ^ (t + 1)) + (A.testBit t).toNat := by
  rw [Nat.toNat_testBit, Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_add_mod]

/-- The bits of `A` below `t + 1`: those below `t`, and bit `t`. -/
theorem mod_two_pow_succ (A t : Nat) : A % 2 ^ (t + 1) = A % 2 ^ t + (A.testBit t).toNat * 2 ^ t := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm (2 ^ t)]

/-- At `T = 64 m` with fewer than `|b|` words of `a` above them: the quotient bits above `T` are 0 and the remainder is
those words. -/
theorem qv_rv_start (a b : List (BitVec 64)) (m : Nat) (hcb : Canonical b) (hm : (a.drop m).length < b.length) :
    qv (natOfWords a) (natOfWords b) (64 * m) = natOfWords (a.take m) ∧
      rv (natOfWords a) (natOfWords b) (64 * m) = natOfWords (a.drop m) := by
  have h := natOfWords_take_drop a m
  have ht : natOfWords (a.take m) < 2 ^ (64 * m) :=
    Nat.lt_of_lt_of_le (natOfWords_lt _)
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 64 (by rw [List.length_take]; omega)))
  have hd : natOfWords a / 2 ^ (64 * m) = natOfWords (a.drop m) := by
    rw [h, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ht, Nat.zero_add]
  have hr : natOfWords a % 2 ^ (64 * m) = natOfWords (a.take m) := by
    rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  have hB := natOfWords_lt_of_length_lt (a.drop m) b hcb hm
  unfold qv rv
  rw [hd, hr, Nat.div_eq_of_lt hB, Nat.mod_eq_of_lt hB, Nat.zero_mul, Nat.zero_add]
  exact ⟨rfl, rfl⟩

theorem qv_zero (A B : Nat) : qv A B 0 = A / B := by
  simp [qv, Nat.mod_one]

theorem rv_zero (A B : Nat) : rv A B 0 = A % B := by
  simp [rv]

/-- Bit `t` of the quotient buffer at the head is bit `t` of `a`. -/
theorem qv_testBit (A B t : Nat) : (qv A B (t + 1)).testBit t = A.testBit t := by
  unfold qv
  rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  simp

/-- Taking bit `t` out. -/
theorem qv_clear (A B t : Nat) : qv A B (t + 1) = qc A B t + (A.testBit t).toNat * 2 ^ t := by
  unfold qv qc
  rw [mod_two_pow_succ A t, Nat.add_assoc]

theorem qc_testBit (A B t : Nat) : (qc A B t).testBit t = false := by
  unfold qc
  have h : A % 2 ^ t < 2 ^ (t + 1) :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ h]
  simp

theorem rv_lt {A B T : Nat} (hB : 0 < B) : rv A B T < B := by
  unfold rv
  exact Nat.mod_lt _ hB

theorem r2_lt {A B t : Nat} (hB : 0 < B) : r2 A B t < 2 * B := by
  unfold r2
  have h1 := rv_lt (A := A) (T := t + 1) hB
  have h2 : (A.testBit t).toNat ≤ 1 := Bool.toNat_le _
  omega

/-- The bits of `A` from `t` up, against `B`: the doubled remainder and twice the quotient above. -/
theorem step_core (A B t : Nat) : A / 2 ^ t = r2 A B t + B * (2 * (A / 2 ^ (t + 1) / B)) := by
  unfold r2 rv
  have h1 := div_two_pow_succ A t
  have h2 := Nat.div_add_mod (A / 2 ^ (t + 1)) B
  generalize A / 2 ^ (t + 1) = H at h1 h2 ⊢
  generalize A / 2 ^ t = X at h1 ⊢
  generalize H / B = q at h2 ⊢
  generalize H % B = r at h2 ⊢
  rw [Nat.mul_left_comm]
  generalize B * q = m at h2 ⊢
  omega

/-- The quotient bit is 0 (`R2 < B`): the head of the next iteration. -/
theorem step_lt {A B t : Nat} (h : r2 A B t < B) : qc A B t = qv A B t ∧ r2 A B t = rv A B t := by
  have hB : 0 < B := by omega
  have hc := step_core A B t
  have hdiv : A / 2 ^ t / B = 2 * (A / 2 ^ (t + 1) / B) := by
    rw [hc, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h, Nat.zero_add]
  have hmod : A / 2 ^ t % B = r2 A B t := by
    rw [hc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  constructor
  · unfold qc qv
    rw [hdiv]
    generalize A / 2 ^ (t + 1) / B = q
    rw [Nat.pow_succ]
    ac_rfl
  · unfold rv
    exact hmod.symm

/-- The quotient bit is 1 (`R2 ≥ B`): the head of the next iteration after the subtraction and the `orq`. -/
theorem step_ge {A B t : Nat} (hB : 0 < B) (h : B ≤ r2 A B t) :
    qc A B t + 2 ^ t = qv A B t ∧ r2 A B t - B = rv A B t := by
  have hc := step_core A B t
  have hlt := r2_lt (A := A) (t := t) hB
  have hc' : A / 2 ^ t = (r2 A B t - B) + B * (2 * (A / 2 ^ (t + 1) / B) + 1) := by
    rw [hc, Nat.mul_succ]
    omega
  have hlt' : r2 A B t - B < B := by omega
  have hdiv : A / 2 ^ t / B = 2 * (A / 2 ^ (t + 1) / B) + 1 := by
    rw [hc', Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hlt', Nat.zero_add]
  have hmod : A / 2 ^ t % B = r2 A B t - B := by
    rw [hc', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt']
  constructor
  · unfold qc qv
    rw [hdiv]
    generalize A / 2 ^ (t + 1) / B = q
    rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul]
    ac_rfl
  · unfold rv
    exact hmod.symm

/-! ### The doubling chain `R = 2 R + β` over `lb + 1` words (`adcq %rax, %rax` with the carry mask) -/

/-- The words and the carry after `j` words of the doubling of `R` with the bit `β` brought in. -/
def dblLoop (R : List (BitVec 64)) (β : Bool) : Nat → List (BitVec 64) × Bool
  | 0 => ([], β)
  | j + 1 =>
    let p := dblLoop R β j
    (p.1 ++ [R.getD j 0#64 + R.getD j 0#64 + BitVec.ofNat 64 p.2.toNat],
      decide (2 ^ 64 ≤ 2 * (R.getD j 0#64).toNat + p.2.toNat))

theorem dblLoop_length (R : List (BitVec 64)) (β : Bool) (j : Nat) : (dblLoop R β j).1.length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [dblLoop, List.length_append, ih, List.length_singleton]

theorem dblLoop_succ_fst (R : List (BitVec 64)) (β : Bool) (j : Nat) :
    (dblLoop R β (j + 1)).1 = (dblLoop R β j).1 ++
      [R.getD j 0#64 + R.getD j 0#64 + BitVec.ofNat 64 (dblLoop R β j).2.toNat] := rfl

theorem dblLoop_succ_snd (R : List (BitVec 64)) (β : Bool) (j : Nat) :
    (dblLoop R β (j + 1)).2 = decide (2 ^ 64 ≤ 2 * (R.getD j 0#64).toNat + (dblLoop R β j).2.toNat) := rfl

/-- One word of the doubling, in numbers. -/
theorem dbl_word (x : BitVec 64) (c : Bool) :
    (x + x + BitVec.ofNat 64 c.toNat).toNat + (decide (2 ^ 64 ≤ 2 * x.toNat + c.toNat)).toNat * 2 ^ 64 =
      2 * x.toNat + c.toNat := by
  have hx := x.isLt
  have hc : c.toNat ≤ 1 := Bool.toNat_le _
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 64)]
  by_cases h : 2 ^ 64 ≤ 2 * x.toNat + c.toNat
  · simp only [h, decide_true, Bool.toNat_true]; omega
  · simp only [h, decide_false, Bool.toNat_false]; omega

theorem dblLoop_value (R : List (BitVec 64)) (β : Bool) (j : Nat) :
    natOfWords (dblLoop R β j).1 + (dblLoop R β j).2.toNat * 2 ^ (64 * j) =
      2 * natOfWords (R.take j) + β.toNat := by
  induction j with
  | zero => simp [dblLoop]
  | succ j ih =>
    rw [dblLoop_succ_fst, dblLoop_succ_snd, natOfWords_concat, dblLoop_length, natOfWords_take_succ]
    have hw := dbl_word (R.getD j 0#64) (dblLoop R β j).2
    generalize (R.getD j 0#64 + R.getD j 0#64 + BitVec.ofNat 64 (dblLoop R β j).2.toNat).toNat = d at hw ⊢
    generalize (decide (2 ^ 64 ≤ 2 * (R.getD j 0#64).toNat + (dblLoop R β j).2.toNat)).toNat = c' at hw ⊢
    generalize (dblLoop R β j).2.toNat = c at hw ih ⊢
    generalize (R.getD j 0#64).toNat = x at hw ⊢
    generalize natOfWords (dblLoop R β j).1 = W at ih ⊢
    generalize natOfWords (R.take j) = T at ih ⊢
    have hpow : 2 ^ (64 * (j + 1)) = 2 ^ (64 * j) * 2 ^ 64 := by rw [Nat.mul_add 64, Nat.mul_one, Nat.pow_add]
    rw [hpow]
    generalize 2 ^ (64 * j) = P at ih ⊢
    have e1 : P * (d + c' * 2 ^ 64) = P * (2 * x + c) := by rw [hw]
    grind

/-- At the end of the chain (all `n` words of `R`, the doubled value below `2^(64 n)`): no carry out, the value
doubled. -/
theorem dblLoop_end (R : List (BitVec 64)) (β : Bool) {n : Nat} (hn : R.length = n)
    (hlt : 2 * natOfWords R + β.toNat < 2 ^ (64 * n)) :
    (dblLoop R β n).2 = false ∧ natOfWords (dblLoop R β n).1 = 2 * natOfWords R + β.toNat := by
  have hv := dblLoop_value R β n
  rw [natOfWords_take_of_le R (by omega)] at hv
  cases hc : (dblLoop R β n).2
  · rw [hc, Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at hv
    exact ⟨rfl, hv⟩
  · rw [hc, Bool.toNat_true, Nat.one_mul] at hv
    omega

/-! ### The comparison from the top word -/

/-- Comparing two numbers of `lb + 1` and `lb` words from word `j - 1` down: the words at `j .. lb - 1` are equal and
the top word of `R` is 0. -/
def TopEq (R b : List (BitVec 64)) (j : Nat) : Prop :=
  R.getD b.length 0#64 = 0#64 ∧ ∀ i, j ≤ i → i < b.length → R.getD i 0#64 = b.getD i 0#64

/-- Equal words from `j` to `m` add the same to both prefixes. -/
theorem natOfWords_take_congr (R b : List (BitVec 64)) {j m : Nat} (hjm : j ≤ m)
    (h : ∀ i, j ≤ i → i < m → R.getD i 0#64 = b.getD i 0#64) :
    natOfWords (R.take m) + natOfWords (b.take j) = natOfWords (b.take m) + natOfWords (R.take j) := by
  induction m with
  | zero =>
    have : j = 0 := by omega
    subst this; omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hjm with e | e
    · rw [e]; omega
    · rw [natOfWords_take_succ, natOfWords_take_succ, h m (by omega) (by omega)]
      have := ih (by omega) (fun i h1 h2 => h i h1 (by omega))
      omega

/-- A list of `lb + 1` words reads as its first `lb` words and its top word. -/
theorem natOfWords_top (R : List (BitVec 64)) {n : Nat} (hR : R.length = n + 1) :
    natOfWords R = natOfWords (R.take n) + 2 ^ (64 * n) * (R.getD n 0#64).toNat := by
  rw [← natOfWords_take_succ, natOfWords_take_of_le R (by omega)]

/-- All words equal: `R = B`. -/
theorem topEq_zero {R b : List (BitVec 64)} (hR : R.length = b.length + 1) (h : TopEq R b 0) :
    natOfWords R = natOfWords b := by
  rw [natOfWords_top R hR, h.1]
  have hc := natOfWords_take_congr R b (Nat.zero_le b.length) (fun i _ h2 => h.2 i (Nat.zero_le i) h2)
  rw [natOfWords_take_of_le b (Nat.le_refl _)] at hc
  simp only [List.take_zero, natOfWords_nil, Nat.add_zero] at hc
  simp only [BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero]
  exact hc

/-- The first difference from the top decides: above. -/
theorem topEq_gt {R b : List (BitVec 64)} {j : Nat} (hR : R.length = b.length + 1) (hj : j < b.length)
    (h : TopEq R b (j + 1)) (hgt : (b.getD j 0#64).toNat < (R.getD j 0#64).toNat) :
    natOfWords b < natOfWords R := by
  rw [natOfWords_top R hR, h.1]
  have hc := natOfWords_take_congr R b (by omega : j + 1 ≤ b.length) h.2
  rw [natOfWords_take_of_le b (Nat.le_refl _), natOfWords_take_succ, natOfWords_take_succ] at hc
  have h1 := natOfWords_take_lt b j
  have h2 := Nat.mul_le_mul_left (2 ^ (64 * j)) (Nat.succ_le_of_lt hgt)
  rw [Nat.mul_succ] at h2
  simp only [BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero]
  omega

/-- The first difference from the top decides: below. -/
theorem topEq_lt {R b : List (BitVec 64)} {j : Nat} (hR : R.length = b.length + 1) (hj : j < b.length)
    (h : TopEq R b (j + 1)) (hlt : (R.getD j 0#64).toNat < (b.getD j 0#64).toNat) :
    natOfWords R < natOfWords b := by
  rw [natOfWords_top R hR, h.1]
  have hc := natOfWords_take_congr R b (by omega : j + 1 ≤ b.length) h.2
  rw [natOfWords_take_of_le b (Nat.le_refl _), natOfWords_take_succ, natOfWords_take_succ] at hc
  have h1 := natOfWords_take_lt R j
  have h2 := Nat.mul_le_mul_left (2 ^ (64 * j)) (Nat.succ_le_of_lt hlt)
  rw [Nat.mul_succ] at h2
  simp only [BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero]
  omega

/-- Equal word: one step down. -/
theorem topEq_step {R b : List (BitVec 64)} {j : Nat} (h : TopEq R b (j + 1))
    (heq : R.getD j 0#64 = b.getD j 0#64) : TopEq R b j := by
  refine ⟨h.1, fun i hi1 hi2 => ?_⟩
  rcases Nat.eq_or_lt_of_le hi1 with e | e
  · subst e; exact heq
  · exact h.2 i e hi2

/-- A top word not 0: `R ≥ 2^(64 lb) > B`. -/
theorem top_ne_gt {R b : List (BitVec 64)} (hR : R.length = b.length + 1) (htop : R.getD b.length 0#64 ≠ 0#64) :
    natOfWords b < natOfWords R := by
  have hb := natOfWords_lt b
  rw [natOfWords_top R hR]
  have h1 : 1 ≤ (R.getD b.length 0#64).toNat := by
    rcases Nat.eq_zero_or_pos (R.getD b.length 0#64).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) htop
    · exact h
  have := Nat.mul_le_mul_left (2 ^ (64 * b.length)) h1
  omega

/-! ### The borrow chain `R = R - B` over `lb` words, then the top word -/

/-- The whole subtraction: the `lb` words of the chain and the top word less the borrow read as `R - B`. -/
theorem subLoop_end (R b : List (BitVec 64)) {n : Nat} (hb : b.length = n) (hR : R.length = n + 1)
    (hge : natOfWords b ≤ natOfWords R) :
    natOfWords ((subLoop R b n).1 ++
        [R.getD n 0#64 - 0#64 - BitVec.ofNat 64 (subLoop R b n).2.toNat]) =
      natOfWords R - natOfWords b := by
  have hv := subLoop_value R b n
  rw [natOfWords_take_of_le b (by omega)] at hv
  have hRv := natOfWords_top R hR
  have hw := sub_word (R.getD n 0#64) 0#64 (subLoop R b n).2
  have hlt := natOfWords_lt (subLoop R b n).1
  rw [subLoop_length] at hlt
  rw [natOfWords_concat, subLoop_length]
  simp only [BitVec.toNat_zero, Nat.add_zero, Nat.zero_add] at hw
  generalize (subLoop R b n).2 = c at hv hw ⊢
  generalize natOfWords (subLoop R b n).1 = W at hv hlt ⊢
  generalize natOfWords (R.take n) = T at hv hRv
  generalize (R.getD n 0#64 - 0#64 - BitVec.ofNat 64 c.toNat).toNat = d at hw ⊢
  generalize (R.getD n 0#64).toNat = x at hw hRv
  generalize 2 ^ (64 * n) = P at hv hRv hlt ⊢
  generalize natOfWords R = NR at hRv hge ⊢
  generalize natOfWords b = NB at hv hge ⊢
  cases c
  · simp only [Bool.toNat_false, Nat.add_zero, Nat.zero_mul] at hw hv
    have hx : ¬ x < 0 := Nat.not_lt_zero x
    simp only [hx, decide_false, Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at hw
    subst hw
    omega
  · simp only [Bool.toNat_true, Nat.one_mul] at hw hv
    by_cases hx : x < 1
    · have hx0 : x = 0 := by omega
      subst hx0
      simp only [Nat.mul_zero, Nat.add_zero] at hRv
      omega
    · simp only [hx, decide_false, Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at hw
      have e : P * (d + 1) = P * x := by rw [hw]
      rw [Nat.mul_succ] at e
      omega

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

/-- The shift count `shlq %cl` takes from `rcx = t`: `t % 64`. -/
theorem shiftCount (r : BitVec 64) : (r.take 8).toNat &&& 0x3f = r.toNat % 64 := by
  rw [BitVec.take, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, show (0x3f : Nat) = 2 ^ 6 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide)]

/-- `1 <<< k` (`movl $1, %edi; shlq %cl, %rdi`), as a number. -/
theorem one_shl_toNat {k : Nat} (hk : k < 64) : ((1#64) <<< k).toNat = 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.one_mod_eq_one.mpr (by decide),
    Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)]

/-- A clear bit set by `|||` is an addition. -/
theorem nat_or_two_pow (x k : Nat) (h : x.testBit k = false) : x ||| 2 ^ k = x + 2 ^ k := by
  have hm := mod_two_pow_succ x k
  rw [h, Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at hm
  have hb : x % 2 ^ (k + 1) < 2 ^ k := by rw [hm]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hx := Nat.div_add_mod x (2 ^ (k + 1))
  have hb2 : x % 2 ^ (k + 1) + 2 ^ k < 2 ^ (k + 1) := by
    have : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    omega
  conv => lhs; rw [← hx]
  rw [Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.or_assoc,
    Nat.or_two_pow_eq_add_of_lt hb, ← Nat.two_pow_add_eq_or_of_lt hb2]
  omega

/-- A set bit flipped by `^^^` is a subtraction. -/
theorem nat_xor_two_pow (x k : Nat) (h : x.testBit k = true) : (x ^^^ 2 ^ k) + 2 ^ k = x := by
  have hz : (x ^^^ 2 ^ k).testBit k = false := by
    rw [Nat.testBit_xor, Nat.testBit_two_pow_self, h]; rfl
  rw [← nat_or_two_pow _ _ hz]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hi : k = i
  · subst hi; simp [h]
  · simp [hi]

/-- `andq` with one bit, as a number: that bit's place value or 0. -/
theorem and_bit_toNat (y : BitVec 64) {k : Nat} (hk : k < 64) :
    (y &&& ((1#64) <<< k)).toNat = if y.getLsbD k then 2 ^ k else 0 := by
  rw [BitVec.toNat_and, one_shl_toNat hk]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow, BitVec.testBit_toNat]
  by_cases hi : k = i
  · subst hi
    cases y.getLsbD k <;> simp [Nat.testBit_two_pow_self]
  · cases hb : y.getLsbD k
    · simp [hi]
    · simp [hi]

/-- `andq` with one bit: not zero exactly when that bit is set. -/
theorem and_bit_ne (y : BitVec 64) {k : Nat} (hk : k < 64) : (y &&& ((1#64) <<< k) != 0#64) = y.getLsbD k := by
  have h := and_bit_toNat y hk
  have hp := Nat.two_pow_pos k
  cases hb : y.getLsbD k
  · rw [hb] at h
    have : y &&& ((1#64) <<< k) = 0#64 := BitVec.eq_of_toNat_eq (by rw [h]; rfl)
    rw [this]; rfl
  · rw [hb] at h
    rw [bne_iff_ne]
    intro e
    rw [e] at h
    simp at h
    omega

/-- `xorq` of the bit taken out by `andq`: the bit cleared. -/
theorem xor_and_bit (y : BitVec 64) {k : Nat} (hk : k < 64) :
    (y ^^^ (y &&& ((1#64) <<< k))).toNat + (y.getLsbD k).toNat * 2 ^ k = y.toNat := by
  rw [BitVec.toNat_xor, and_bit_toNat y hk]
  cases hb : y.getLsbD k
  · simp
  · simp only [↓reduceIte, Bool.toNat_true, Nat.one_mul]
    rw [← BitVec.testBit_toNat] at hb
    exact nat_xor_two_pow _ _ hb

/-- `orq` of a bit that is clear. -/
theorem or_bit (y : BitVec 64) {k : Nat} (hk : k < 64) (h : y.getLsbD k = false) :
    (y ||| ((1#64) <<< k)).toNat = y.toNat + 2 ^ k := by
  rw [BitVec.toNat_or, one_shl_toNat hk]
  rw [← BitVec.testBit_toNat] at h
  exact nat_or_two_pow _ _ h

/-- `adcq %rax, %rax` with `rax = x`: the carry out. -/
theorem adc_self_cf (x : BitVec 64) (c : Bool) :
    (X86WP.Flags.adc (w := .W64) x x c).cf = decide (2 ^ 64 ≤ 2 * x.toNat + c.toNat) := by
  rw [ConLecheX86.Pilot.adc_cf]
  have e : x.toNat + x.toNat + c.toNat = 2 * x.toNat + c.toNat := by omega
  rw [e]

/-- `sbbq %rax, m` with `m = x`, `rax = y`: the borrow out. -/
theorem sbb_cf (x y : BitVec 64) (c : Bool) :
    (X86WP.Flags.sbb (w := .W64) x y c).cf = decide (x.toNat < y.toNat + c.toNat) :=
  ConLecheX86.Isa.sbb_cf_64 x y c

end ConLecheX86.Prove.Nat
