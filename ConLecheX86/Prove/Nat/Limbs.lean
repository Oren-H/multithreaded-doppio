-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.Pilot.Words

namespace ConLecheX86.Limbs

open ConLecheX86

/-! ## Splitting a word list -/

theorem natOfWords_take_drop (l : List (BitVec 64)) (n : Nat) :
    natOfWords l = natOfWords (l.take n) + 2 ^ (64 * n) * natOfWords (l.drop n) := by
  by_cases h : n ≤ l.length
  · conv => lhs; rw [← List.take_append_drop n l]
    rw [natOfWords_append, List.length_take_of_le h]
  · rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]
    simp

theorem natOfWords_drop_succ (l : List (BitVec 64)) (i : Nat) (hi : i < l.length) :
    natOfWords (l.drop i) = (l.getD i 0#64).toNat + 2 ^ 64 * natOfWords (l.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi, natOfWords_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some]

theorem getD_eq_zero_of_le (l : List (BitVec 64)) {i : Nat} (h : l.length ≤ i) : l.getD i 0#64 = 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem natOfWords_take_lt (l : List (BitVec 64)) (i : Nat) : natOfWords (l.take i) < 2 ^ (64 * i) := by
  have h := natOfWords_lt (l.take i)
  have hl : (l.take i).length ≤ i := by rw [List.length_take]; omega
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))

/-! ## The strip loop -/

/-- Zero words from `r` up to `n` add nothing. -/
theorem natOfWords_take_zeros (l : List (BitVec 64)) {r n : Nat} (hrn : r ≤ n)
    (hz : ∀ j, r ≤ j → j < n → l.getD j 0#64 = 0#64) :
    natOfWords (l.take n) = natOfWords (l.take r) := by
  induction n with
  | zero =>
    have : r = 0 := by omega
    subst this; rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hrn with h | h
    · rw [h]
    · rw [natOfWords_take_succ, hz n (by omega) (by omega),
        ih (by omega) (fun j h1 h2 => hz j h1 (by omega))]
      simp

/-- A prefix whose top word is not 0 is canonical. -/
theorem canonical_take_of_top (l : List (BitVec 64)) {r : Nat} (hr : r ≤ l.length)
    (h : r = 0 ∨ l.getD (r - 1) 0#64 ≠ 0#64) : Canonical (l.take r) := by
  by_cases hr0 : r = 0
  · subst hr0; exact Or.inl rfl
  · refine Or.inr ?_
    have h' : l.getD (r - 1) 0#64 ≠ 0#64 := h.resolve_left hr0
    have hlt : r - 1 < l.length := by omega
    rw [List.getLast?_take, ite_eq_right_of_eq_false _ _ (eq_false hr0), List.getElem?_eq_getElem hlt, Option.some_or]
    intro he
    apply h'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact Option.some.inj he

/-- The strip loop's exit: `out[r, n)` all zero and (`r = 0` or `out[r-1] ≠ 0`) give the same number as
`out.take n`, canonical. -/
theorem strip_exit (l : List (BitVec 64)) {r n : Nat} (hrn : r ≤ n) (hn : n ≤ l.length)
    (hz : ∀ j, r ≤ j → j < n → l.getD j 0#64 = 0#64) (htop : r = 0 ∨ l.getD (r - 1) 0#64 ≠ 0#64) :
    natOfWords (l.take r) = natOfWords (l.take n) ∧ Canonical (l.take r) :=
  ⟨(natOfWords_take_zeros l hrn hz).symm, canonical_take_of_top l (by omega) htop⟩

/-- One step of the strip loop: `out[r-1] = 0` extends the zero run down by one. -/
theorem strip_step (l : List (BitVec 64)) {r n : Nat} (hr : 0 < r)
    (hz : ∀ j, r ≤ j → j < n → l.getD j 0#64 = 0#64) (h0 : l.getD (r - 1) 0#64 = 0#64) :
    ∀ j, r - 1 ≤ j → j < n → l.getD j 0#64 = 0#64 := by
  intro j h1 h2
  by_cases hj : j = r - 1
  · rw [hj]; exact h0
  · exact hz j (by omega) h2

/-! ## Comparison -/

/-- A canonical list with more words is a larger number. -/
theorem natOfWords_lt_of_length_lt (a b : List (BitVec 64)) (hb : Canonical b) (h : a.length < b.length) :
    natOfWords a < natOfWords b := by
  have hne : b ≠ [] := by intro e; rw [e] at h; simp at h
  have h1 := natOfWords_lt a
  have h2 := natOfWords_ge_of_canonical b hb hne
  have h3 : 2 ^ (64 * a.length) ≤ 2 ^ (64 * (b.length - 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Two lists equal above word `i`, and word `i` of `a` below that of `b`: `a` is the smaller number. -/
theorem natOfWords_lt_of_top (a b : List (BitVec 64)) (i : Nat) (ha : i < a.length) (hb : i < b.length)
    (hd : a.drop (i + 1) = b.drop (i + 1)) (hlt : (a.getD i 0#64).toNat < (b.getD i 0#64).toNat) :
    natOfWords a < natOfWords b := by
  rw [natOfWords_take_drop a i, natOfWords_take_drop b i, natOfWords_drop_succ a i ha,
    natOfWords_drop_succ b i hb, hd]
  have h1 := natOfWords_take_lt a i
  generalize natOfWords (a.take i) = A at h1 ⊢
  generalize natOfWords (b.take i) = B
  generalize natOfWords (b.drop (i + 1)) = D
  generalize (a.getD i 0#64).toNat = x at hlt ⊢
  generalize (b.getD i 0#64).toNat = y at hlt ⊢
  generalize hP : 2 ^ (64 * i) = P at h1 ⊢
  have : P * (x + 2 ^ 64 * D) + P ≤ P * (y + 2 ^ 64 * D) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left P (by omega)
  omega

/-- One step of the top-down comparison: equal words at `i` extend the equal top part. -/
theorem drop_eq_of_getD_eq (a b : List (BitVec 64)) (i : Nat) (ha : i < a.length) (hb : i < b.length)
    (hd : a.drop (i + 1) = b.drop (i + 1)) (he : a.getD i 0#64 = b.getD i 0#64) : a.drop i = b.drop i := by
  rw [List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb, hd]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some] at he
  rw [he]

/-- The code `nat_cmp` returns for an `Ordering`: its constructor index. -/
def ordCode : Ordering → Nat
  | .lt => 0
  | .eq => 1
  | .gt => 2

theorem ordCode_lt {x y : Nat} (h : x < y) : ordCode (compare x y) = 0 := by
  rw [Nat.compare_eq_lt.mpr h]; rfl

theorem ordCode_gt {x y : Nat} (h : y < x) : ordCode (compare x y) = 2 := by
  rw [Nat.compare_eq_gt.mpr h]; rfl

theorem ordCode_eq {x y : Nat} (h : x = y) : ordCode (compare x y) = 1 := by
  rw [Nat.compare_eq_eq.mpr h]; rfl

/-! ## The borrow chain of a subtraction loop -/

/-- The words and the borrow after `i` words of `A - B`: word `j` is `A[j] - B[j] - borrow` (mod 2^64; missing
words read as 0), the borrow out is `A[j] < B[j] + borrow`. -/
def subLoop (A B : List (BitVec 64)) : Nat → List (BitVec 64) × Bool
  | 0 => ([], false)
  | i + 1 =>
    let r := subLoop A B i
    (r.1 ++ [A.getD i 0#64 - B.getD i 0#64 - BitVec.ofNat 64 r.2.toNat],
      decide ((A.getD i 0#64).toNat < (B.getD i 0#64).toNat + r.2.toNat))

theorem subLoop_length (A B : List (BitVec 64)) : ∀ i, (subLoop A B i).1.length = i
  | 0 => rfl
  | i + 1 => by simp only [subLoop, List.length_append, subLoop_length A B i, List.length_singleton]

theorem subLoop_succ_fst (A B : List (BitVec 64)) (i : Nat) :
    (subLoop A B (i + 1)).1 = (subLoop A B i).1 ++
      [A.getD i 0#64 - B.getD i 0#64 - BitVec.ofNat 64 (subLoop A B i).2.toNat] := rfl

theorem subLoop_succ_snd (A B : List (BitVec 64)) (i : Nat) :
    (subLoop A B (i + 1)).2 =
      decide ((A.getD i 0#64).toNat < (B.getD i 0#64).toNat + (subLoop A B i).2.toNat) := rfl

/-- One word of the subtraction, in numbers. -/
theorem sub_word (x y : BitVec 64) (c : Bool) :
    (x - y - BitVec.ofNat 64 c.toNat).toNat + y.toNat + c.toNat =
      x.toNat + (decide (x.toNat < y.toNat + c.toNat)).toNat * 2 ^ 64 := by
  have hx := x.isLt; have hy := y.isLt
  have hc : c.toNat ≤ 1 := by cases c <;> decide
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 64)]
  by_cases h : x.toNat < y.toNat + c.toNat
  · simp only [h, decide_true, Bool.toNat_true]; omega
  · simp only [h, decide_false, Bool.toNat_false]; omega

/-- The loop's words and borrow: `w + B = A + borrow·2^(64 i)` on the prefixes. -/
theorem subLoop_value (A B : List (BitVec 64)) : ∀ i,
    natOfWords (subLoop A B i).1 + natOfWords (B.take i) =
      natOfWords (A.take i) + (subLoop A B i).2.toNat * 2 ^ (64 * i)
  | 0 => by simp [subLoop]
  | i + 1 => by
    have ih := subLoop_value A B i
    rw [subLoop_succ_fst, subLoop_succ_snd, natOfWords_concat, subLoop_length, natOfWords_take_succ,
      natOfWords_take_succ]
    have hw := sub_word (A.getD i 0#64) (B.getD i 0#64) (subLoop A B i).2
    generalize (A.getD i 0#64 - B.getD i 0#64 - BitVec.ofNat 64 (subLoop A B i).2.toNat).toNat = d at hw ⊢
    generalize (decide ((A.getD i 0#64).toNat < (B.getD i 0#64).toNat + (subLoop A B i).2.toNat)).toNat = c'
      at hw ⊢
    generalize (subLoop A B i).2.toNat = c at hw ih ⊢
    generalize (A.getD i 0#64).toNat = x at hw ⊢
    generalize (B.getD i 0#64).toNat = y at hw ⊢
    generalize natOfWords (subLoop A B i).1 = W at ih ⊢
    generalize natOfWords (A.take i) = A' at ih ⊢
    generalize natOfWords (B.take i) = B' at ih ⊢
    have hpow : 2 ^ (64 * (i + 1)) = 2 ^ (64 * i) * 2 ^ 64 := by rw [Nat.mul_add 64, Nat.mul_one, Nat.pow_add]
    rw [hpow]
    generalize 2 ^ (64 * i) = P at ih ⊢
    have e1 : P * (d + y + c) = P * (x + c' * 2 ^ 64) := by rw [hw]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at e1
    have e2 : P * (c' * 2 ^ 64) = c' * (P * 2 ^ 64) := by
      rw [Nat.mul_comm c', ← Nat.mul_assoc, Nat.mul_comm (P * 2 ^ 64)]
    have e3 : c * P = P * c := Nat.mul_comm c P
    omega

/-- The subtraction loop's exit with no borrow: the words are `A - B`. -/
theorem subLoop_exit_noborrow (A B : List (BitVec 64)) (n : Nat) (hA : A.length ≤ n) (hB : B.length ≤ n)
    (hc : (subLoop A B n).2 = false) :
    natOfWords (subLoop A B n).1 = natOfWords A - natOfWords B := by
  have hv := subLoop_value A B n
  rw [hc, natOfWords_take_of_le _ hA, natOfWords_take_of_le _ hB] at hv
  simp only [Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at hv
  omega

/-- The subtraction loop's exit with a borrow out of the top word: `A < B`, so the truncated difference is 0. -/
theorem subLoop_exit_borrow (A B : List (BitVec 64)) (n : Nat) (hA : A.length ≤ n) (hB : B.length ≤ n)
    (hc : (subLoop A B n).2 = true) : natOfWords A < natOfWords B := by
  have hv := subLoop_value A B n
  rw [hc, natOfWords_take_of_le _ hA, natOfWords_take_of_le _ hB] at hv
  have hw := natOfWords_lt (subLoop A B n).1
  rw [subLoop_length] at hw
  simp only [Bool.toNat_true, Nat.one_mul] at hv
  omega

/-! ## The carry-word chain of a multiply-by-one-word-and-add loop -/

/-- The words and the carry word after `i` words of `A * m + c`: word `j` is the low half of
`A[j] * m + k_j`, the next carry word `k_(j+1)` its high half, `k_0 = c`. -/
def mulLoop (A : List (BitVec 64)) (m c : BitVec 64) : Nat → List (BitVec 64) × BitVec 64
  | 0 => ([], c)
  | i + 1 =>
    let r := mulLoop A m c i
    let p := (A.getD i 0#64).toNat * m.toNat + r.2.toNat
    (r.1 ++ [BitVec.ofNat 64 p], BitVec.ofNat 64 (p / 2 ^ 64))

theorem mulLoop_length (A : List (BitVec 64)) (m c : BitVec 64) : ∀ i, (mulLoop A m c i).1.length = i
  | 0 => rfl
  | i + 1 => by simp only [mulLoop, List.length_append, mulLoop_length A m c i, List.length_singleton]

theorem mulLoop_succ (A : List (BitVec 64)) (m c : BitVec 64) (i : Nat) :
    mulLoop A m c (i + 1) =
      ((mulLoop A m c i).1 ++ [BitVec.ofNat 64 ((A.getD i 0#64).toNat * m.toNat + (mulLoop A m c i).2.toNat)],
        BitVec.ofNat 64 (((A.getD i 0#64).toNat * m.toNat + (mulLoop A m c i).2.toNat) / 2 ^ 64)) := rfl

/-- The high half of `x * m + k` fits in a word. -/
theorem mul_add_div_lt (x m k : Nat) (hx : x < 2 ^ 64) (hm : m < 2 ^ 64) (hk : k < 2 ^ 64) :
    (x * m + k) / 2 ^ 64 < 2 ^ 64 := by
  have h1 : x * m ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  apply Nat.div_lt_of_lt_mul
  have : (2 ^ 64 - 1) * (2 ^ 64 - 1) + (2 ^ 64 - 1) < 2 ^ 64 * 2 ^ 64 := by decide
  omega

/-- The loop's words and carry word: `w + k·2^(64 i) = A·m + c` on the prefix. -/
theorem mulLoop_value (A : List (BitVec 64)) (m c : BitVec 64) : ∀ i,
    natOfWords (mulLoop A m c i).1 + (mulLoop A m c i).2.toNat * 2 ^ (64 * i) =
      natOfWords (A.take i) * m.toNat + c.toNat
  | 0 => by simp [mulLoop]
  | i + 1 => by
    have ih := mulLoop_value A m c i
    rw [mulLoop_succ]
    simp only
    have hk := (mulLoop A m c i).2.isLt
    rw [natOfWords_concat, mulLoop_length, natOfWords_take_succ, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (mul_add_div_lt _ _ _ (A.getD i 0#64).isLt m.isLt hk)]
    have hdm := Nat.div_add_mod ((A.getD i 0#64).toNat * m.toNat + (mulLoop A m c i).2.toNat) (2 ^ 64)
    have hpow : 2 ^ (64 * (i + 1)) = 2 ^ (64 * i) * 2 ^ 64 := by rw [Nat.mul_add 64, Nat.mul_one, Nat.pow_add]
    rw [hpow]
    generalize (A.getD i 0#64).toNat = x at hdm ⊢
    generalize hp : x * m.toNat + (mulLoop A m c i).2.toNat = p at hdm ⊢
    generalize (mulLoop A m c i).2.toNat = k at ih hp ⊢
    generalize natOfWords (mulLoop A m c i).1 = W at ih ⊢
    generalize natOfWords (A.take i) = A' at ih ⊢
    generalize 2 ^ (64 * i) = P at ih ⊢
    generalize m.toNat = M at hp ih ⊢
    generalize p / 2 ^ 64 = q at hdm ⊢
    generalize p % 2 ^ 64 = r at hdm ⊢
    have e1 : P * p = P * r + 2 ^ 64 * (P * q) := by
      rw [← hdm, Nat.mul_add, Nat.mul_left_comm]; omega
    have e2 : P * p = P * (x * M) + P * k := by rw [← hp, Nat.mul_add]
    have e3 : q * (P * 2 ^ 64) = 2 ^ 64 * (P * q) := by
      rw [Nat.mul_comm q, Nat.mul_assoc, Nat.mul_comm (2 ^ 64) q, ← Nat.mul_assoc, Nat.mul_comm (P * q)]
    have e4 : (A' + P * x) * M = A' * M + P * (x * M) := by rw [Nat.add_mul, Nat.mul_assoc]
    have e5 : k * P = P * k := Nat.mul_comm k P
    rw [e3, e4]
    omega

/-! ## Word-wise bit operations -/

/-- The words after `i` steps of a word-wise operation: word `j` is `op A[j] B[j]` (missing words read as 0). -/
def opLoop (op : BitVec 64 → BitVec 64 → BitVec 64) (A B : List (BitVec 64)) : Nat → List (BitVec 64)
  | 0 => []
  | i + 1 => opLoop op A B i ++ [op (A.getD i 0#64) (B.getD i 0#64)]

theorem opLoop_length (op : BitVec 64 → BitVec 64 → BitVec 64) (A B : List (BitVec 64)) :
    ∀ i, (opLoop op A B i).length = i
  | 0 => rfl
  | i + 1 => by simp only [opLoop, List.length_append, opLoop_length op A B i, List.length_singleton]

/-- `Nat.bitwise f` of two numbers split at bit `i`. -/
theorem bitwise_split (f : Bool → Bool → Bool) (hf : f false false = false) {i x y X Y : Nat}
    (hx : x < 2 ^ i) (hy : y < 2 ^ i) :
    Nat.bitwise f (x + 2 ^ i * X) (y + 2 ^ i * Y) = Nat.bitwise f x y + 2 ^ i * Nat.bitwise f X Y := by
  have hb : Nat.bitwise f x y < 2 ^ i := Nat.bitwise_lt_two_pow hx hy
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.add_comm x, Nat.add_comm y, Nat.add_comm (Nat.bitwise f x y), Nat.testBit_bitwise hf,
    Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hy, Nat.testBit_two_pow_mul_add _ hb]
  by_cases hj : j < i
  · simp only [hj, ite_true, Nat.testBit_bitwise hf]
  · simp only [hj, ite_false, Nat.testBit_bitwise hf]

/-- The loop's words: `Nat.bitwise f` of the prefixes, when the word operation is `Nat.bitwise f` on `toNat`. -/
theorem opLoop_value (op : BitVec 64 → BitVec 64 → BitVec 64) (f : Bool → Bool → Bool)
    (hf : f false false = false) (hop : ∀ u v : BitVec 64, (op u v).toNat = Nat.bitwise f u.toNat v.toNat)
    (A B : List (BitVec 64)) : ∀ i,
    natOfWords (opLoop op A B i) = Nat.bitwise f (natOfWords (A.take i)) (natOfWords (B.take i))
  | 0 => by simp only [opLoop, natOfWords_nil, List.take_zero]; unfold Nat.bitwise; simp
  | i + 1 => by
    rw [opLoop, natOfWords_concat, opLoop_length, natOfWords_take_succ, natOfWords_take_succ, hop,
      opLoop_value op f hf hop A B i]
    exact (bitwise_split f hf (natOfWords_take_lt A i) (natOfWords_take_lt B i)).symm

theorem opLoop_succ (op : BitVec 64 → BitVec 64 → BitVec 64) (A B : List (BitVec 64)) (i : Nat) :
    opLoop op A B (i + 1) = opLoop op A B i ++ [op (A.getD i 0#64) (B.getD i 0#64)] := rfl

theorem toNat_and_bitwise (u v : BitVec 64) : (u &&& v).toNat = Nat.bitwise and u.toNat v.toNat := by
  rw [BitVec.toNat_and]; rfl

theorem toNat_or_bitwise (u v : BitVec 64) : (u ||| v).toNat = Nat.bitwise or u.toNat v.toNat := by
  rw [BitVec.toNat_or]; rfl

theorem toNat_xor_bitwise (u v : BitVec 64) : (u ^^^ v).toNat = Nat.bitwise bne u.toNat v.toNat := by
  rw [BitVec.toNat_xor]; rfl

/-- The or/xor loops run to the longer length `n`: the whole numbers. -/
theorem opLoop_value_full (op : BitVec 64 → BitVec 64 → BitVec 64) (f : Bool → Bool → Bool)
    (hf : f false false = false) (hop : ∀ u v : BitVec 64, (op u v).toNat = Nat.bitwise f u.toNat v.toNat)
    (A B : List (BitVec 64)) (n : Nat) (hA : A.length ≤ n) (hB : B.length ≤ n) :
    natOfWords (opLoop op A B n) = Nat.bitwise f (natOfWords A) (natOfWords B) := by
  rw [opLoop_value op f hf hop, natOfWords_take_of_le _ hA, natOfWords_take_of_le _ hB]

/-- The and loop runs to the shorter length `n`: the words of the longer above `n` meet zeros. -/
theorem land_take_min (A B : List (BitVec 64)) (n : Nat) (hn : n = min A.length B.length) :
    Nat.land (natOfWords A) (natOfWords B) = Nat.land (natOfWords (A.take n)) (natOfWords (B.take n)) := by
  rw [natOfWords_take_drop A n, natOfWords_take_drop B n]
  rcases Nat.le_total A.length B.length with h | h
  · have hd : A.drop n = [] := List.drop_of_length_le (by omega)
    rw [hd, natOfWords_nil, Nat.mul_zero, Nat.add_zero]
    show Nat.bitwise and _ _ = Nat.bitwise and _ _
    conv => lhs; rw [← Nat.add_zero (natOfWords (A.take n)), ← Nat.mul_zero (2 ^ (64 * n))]
    rw [bitwise_split and rfl (natOfWords_take_lt A n) (natOfWords_take_lt B n)]
    rw [show Nat.bitwise and 0 (natOfWords (List.drop n B)) = 0 &&& natOfWords (List.drop n B) from rfl, Nat.zero_and, Nat.mul_zero, Nat.add_zero]
  · have hd : B.drop n = [] := List.drop_of_length_le (by omega)
    rw [hd, natOfWords_nil, Nat.mul_zero, Nat.add_zero]
    show Nat.bitwise and _ _ = Nat.bitwise and _ _
    conv => lhs; arg 3; rw [← Nat.add_zero (natOfWords (B.take n)), ← Nat.mul_zero (2 ^ (64 * n))]
    rw [bitwise_split and rfl (natOfWords_take_lt A n) (natOfWords_take_lt B n)]
    rw [show Nat.bitwise and (natOfWords (List.drop n A)) 0 = natOfWords (List.drop n A) &&& 0 from rfl, Nat.and_zero, Nat.mul_zero, Nat.add_zero]

end ConLecheX86.Limbs
