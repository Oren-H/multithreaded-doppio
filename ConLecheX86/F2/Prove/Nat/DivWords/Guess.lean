import ConLecheX86.Prove.Nat.DivmodMath

open Kraken.X64

namespace ConLecheX86.F2.Prove.Nat.DivWords

open ConLecheX86.Limbs ConLecheX86.Prove.Nat

/-! ## The guess -/

/-- The digit's guess from the two windows. -/
def guess (U V : Nat) : Nat := min (2 ^ 64 - 1) (U / V)

/-- **The guess is the digit or at most 2 larger**: `V` and `U` are what is left of the divisor and of the dividend behind the same `D`, and `V` has 64 bits. -/
theorem guess_bounds {A B D : Nat} (hB : 0 < B) (hD : 0 < D) (hlt : A < B * 2 ^ 64) (hV : 2 ^ 63 ≤ B / D) :
    A / B ≤ guess (A / D) (B / D) ∧ guess (A / D) (B / D) ≤ A / B + 2 := by
  have hq : A / B < 2 ^ 64 := Nat.div_lt_of_lt_mul hlt
  have h1 : A / B * B ≤ A := Nat.div_mul_le_self A B
  have h2 : A < (A / B + 1) * B := by
    have := Nat.lt_div_mul_add hB (a := A)
    rw [Nat.add_mul, Nat.one_mul]; exact this
  have v1 : B / D * D ≤ B := Nat.div_mul_le_self B D
  have v2 : B < (B / D + 1) * D := by
    have := Nat.lt_div_mul_add hD (a := B)
    rw [Nat.add_mul, Nat.one_mul]; exact this
  generalize hq' : A / B = q at hq h1 h2 ⊢
  generalize B / D = V at hV v1 v2 ⊢
  have hV0 : 0 < V := Nat.lt_of_lt_of_le (by decide) hV
  constructor
  · refine Nat.le_min.mpr ⟨by omega, ?_⟩
    rw [Nat.le_div_iff_mul_le hV0, Nat.le_div_iff_mul_le hD, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left q v1) h1
  · unfold guess
    generalize hg : min (2 ^ 64 - 1) (A / D / V) = g
    have g1 : g ≤ 2 ^ 64 - 1 := by rw [← hg]; exact Nat.min_le_left _ _
    have g2 : g ≤ A / D / V := by rw [← hg]; exact Nat.min_le_right _ _
    refine Nat.le_of_not_lt fun h3 => ?_
    have g3 : g * V * D ≤ A := by
      rw [Nat.le_div_iff_mul_le hV0, Nat.le_div_iff_mul_le hD] at g2; exact g2
    have g4 : g * V * D < (q + 1) * (V + 1) * D := by
      refine Nat.lt_of_le_of_lt g3 (Nat.lt_trans h2 ?_)
      rw [Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left v2 (Nat.succ_pos q)
    have g5 : g * V < (q + 1) * (V + 1) := Nat.lt_of_mul_lt_mul_right g4
    have g6 : (q + 3) * V ≤ g * V := Nat.mul_le_mul_right V h3
    have e1 : (q + 3) * V = q * V + 3 * V := Nat.add_mul q 3 V
    have e2 : (q + 1) * (V + 1) = q * V + V + (q + 1) := by rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega

/-! ## The windows -/

/-- 64 bits and what stands above them: the bits of `x * 2 ^ 64 + y` from `64 - s` on. -/
def window (s x y : Nat) : Nat := (x * 2 ^ 64 + y) / 2 ^ (64 - s)

/-- A window as the double shift computes it. -/
theorem window_word (x y : BitVec 64) {s : Nat} (hs : s < 64) : (x <<< s ||| y >>> 1 >>> (63 - s)).toNat = window s x.toNat y.toNat % 2 ^ 64 := by
  rw [← BitVec.shiftRight_add, show 1 + (63 - s) = 64 - s by omega]
  have hy := y.isLt
  have hp : 2 ^ (64 - s) * 2 ^ s = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  have hP : 0 < 2 ^ (64 - s) := Nat.two_pow_pos _
  have hw : window s x.toNat y.toNat = x.toNat * 2 ^ s + y.toNat / 2 ^ (64 - s) := by
    unfold window
    rw [← hp, show x.toNat * (2 ^ (64 - s) * 2 ^ s) = 2 ^ (64 - s) * (x.toNat * 2 ^ s) by rw [Nat.mul_left_comm], Nat.mul_add_div hP]
  have hlo : y.toNat / 2 ^ (64 - s) < 2 ^ s := by
    apply Nat.div_lt_of_lt_mul; rw [hp]; exact hy
  rw [hw, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have e1 : x.toNat * 2 ^ s % 2 ^ 64 = (x.toNat % 2 ^ (64 - s)) * 2 ^ s := by rw [← hp, Nat.mul_mod_mul_right]
  have e2 : (x.toNat * 2 ^ s + y.toNat / 2 ^ (64 - s)) % 2 ^ 64 = (x.toNat % 2 ^ (64 - s)) * 2 ^ s + y.toNat / 2 ^ (64 - s) := by
    rw [Nat.add_mod, e1, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) (by omega)))]
    apply Nat.mod_eq_of_lt
    have h1 : x.toNat % 2 ^ (64 - s) + 1 ≤ 2 ^ (64 - s) := Nat.mod_lt _ hP
    have h2 := Nat.mul_le_mul_right (2 ^ s) h1
    rw [hp, Nat.add_mul, Nat.one_mul] at h2
    omega
  rw [e2, e1, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hlo]

/-- The top two words of a list and the rest. -/
theorem top_two (l : List (BitVec 64)) {m : Nat} (hl : l.length = m + 2) :
    natOfWords l = natOfWords (l.take m) + ((l.getD (m + 1) 0#64).toNat * 2 ^ 64 + (l.getD m 0#64).toNat) * 2 ^ (64 * m) := by
  have h1 := natOfWords_take_succ l m
  have h2 := natOfWords_take_succ l (m + 1)
  rw [natOfWords_take_of_le l (by omega), h1, show 64 * (m + 1) = 64 * m + 64 by omega, Nat.pow_add] at h2
  rw [h2]
  generalize natOfWords (l.take m) = X
  generalize (l.getD m 0#64).toNat = y
  generalize (l.getD (m + 1) 0#64).toNat = x
  generalize 2 ^ (64 * m) = P
  rw [Nat.add_mul, Nat.mul_comm P y, Nat.mul_comm (P * 2 ^ 64) x, Nat.mul_comm P (2 ^ 64), Nat.mul_assoc x]
  omega

/-- What stands in front of a cut that lies in the upper part. -/
theorem div_upper {X P : Nat} (Y k : Nat) (hX : X < P) : (X + Y * P) / (P * k) = Y / k := by
  have hP : 0 < P := Nat.lt_of_le_of_lt (Nat.zero_le _) hX
  rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hX, Nat.zero_add]

/-- **The divisor's window** stands in its two top words. -/
theorem window_two (l : List (BitVec 64)) {m s : Nat} (hl : l.length = m + 2) :
    natOfWords l / (2 ^ (64 * m) * 2 ^ (64 - s)) = window s (l.getD (m + 1) 0#64).toNat (l.getD m 0#64).toNat := by
  rw [top_two l hl]
  exact div_upper _ _ (natOfWords_take_lt l m)

/-- A window over three words is one over the upper two and a word. -/
theorem window_split (x y z : Nat) {s : Nat} (hs : s < 64) (hz : z < 2 ^ 64) :
    ((x * 2 ^ 64 + y) * 2 ^ 64 + z) / 2 ^ (64 - s) = window s x y * 2 ^ 64 + window s y z % 2 ^ 64 := by
  have hE : 0 < 2 ^ (64 - s) := Nat.two_pow_pos _
  have hp : 2 ^ 64 = 2 ^ (64 - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
  unfold window
  rw [hp] at hz ⊢
  generalize 2 ^ (64 - s) = E at hE hz ⊢
  generalize 2 ^ s = S at hz ⊢
  have hcut : ∀ w u : Nat, (w * (E * S) + u) / E = w * S + u / E := fun w u => by
    rw [Nat.mul_left_comm, Nat.mul_add_div hE]
  have hzS : z / E < S := Nat.div_lt_of_lt_mul hz
  rw [hcut, hcut, hcut]
  have hy := Nat.div_add_mod y E
  have hr : y % E < E := Nat.mod_lt _ hE
  generalize y / E = q at hy ⊢
  generalize y % E = r at hy hr ⊢
  generalize z / E = u at hzS ⊢
  subst hy
  have hlt : r * S + u < E * S := by
    have := Nat.mul_le_mul_right S hr
    rw [Nat.succ_mul] at this; omega
  have e1 : (E * q + r) * S + u = q * (E * S) + (r * S + u) := by rw [Nat.add_mul, Nat.mul_comm E q, Nat.mul_assoc]; omega
  have e2 : (x * (E * S) + (E * q + r)) * S = (x * S + q) * (E * S) + r * S := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_right_comm x (E * S) S, Nat.mul_comm E q, Nat.mul_assoc q]; omega
  rw [e1, Nat.add_comm (q * (E * S)), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt, e2]
  omega

/-- A sum over three places, the lower two taken together. -/
theorem three_words (X P z w β : Nat) : X + P * z + w * (P * β) = X + (w * β + z) * P := by
  rw [Nat.add_mul _ z P, Nat.mul_comm P z, Nat.mul_comm P β, Nat.mul_assoc]; omega

/-- **The dividend's window** stands in its three top words: a high part and a word. -/
theorem window_three (l : List (BitVec 64)) {m s : Nat} (hs : s < 64) (hl : l.length = m + 3) :
    natOfWords l / (2 ^ (64 * m) * 2 ^ (64 - s)) =
      window s (l.getD (m + 2) 0#64).toNat (l.getD (m + 1) 0#64).toNat * 2 ^ 64 + window s (l.getD (m + 1) 0#64).toNat (l.getD m 0#64).toNat % 2 ^ 64 := by
  have hz := (l.getD m 0#64).isLt
  have h1 := top_two (l := l) (m := m + 1) hl
  rw [natOfWords_take_succ l m, show 64 * (m + 1) = 64 * m + 64 by omega, Nat.pow_add] at h1
  have hX := natOfWords_take_lt l m
  rw [h1]
  generalize natOfWords (l.take m) = X at hX ⊢
  generalize (l.getD m 0#64).toNat = z at hz ⊢
  generalize (l.getD (m + 1) 0#64).toNat = y
  generalize (l.getD (m + 1 + 1) 0#64).toNat = x
  generalize 2 ^ (64 * m) = P at hX ⊢
  rw [three_words, div_upper _ _ hX, window_split x y z hs hz]

/-! ## The digit from the words -/

/-- **The guess as the text makes it**: the windows' words `u1`, `u0`, `v`; where `u1` reaches `v` no division is made. -/
def guessW (u1 u0 v : Nat) : Nat := if v ≤ u1 then 2 ^ 64 - 1 else (u1 * 2 ^ 64 + u0) / v

/-- Where the division is made its quotient is a word. -/
theorem guessW_fits {u1 u0 v : Nat} (h : u1 < v) (h0 : u0 < 2 ^ 64) : (u1 * 2 ^ 64 + u0) / v < 2 ^ 64 := by
  apply Nat.div_lt_of_lt_mul
  have := Nat.mul_le_mul_right (2 ^ 64) h
  rw [Nat.succ_mul] at this
  omega

/-- It is the guess. -/
theorem guessW_eq {u1 u0 v : Nat} (hv : 0 < v) (h0 : u0 < 2 ^ 64) : guessW u1 u0 v = guess (u1 * 2 ^ 64 + u0) v := by
  unfold guessW guess
  split
  · rename_i h
    refine (Nat.min_eq_left ?_).symm
    have h1 : 2 ^ 64 ≤ (u1 * 2 ^ 64 + u0) / v := by
      rw [Nat.le_div_iff_mul_le hv, Nat.mul_comm]
      exact Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.le_add_right _ _)
    omega
  · rename_i h
    have := guessW_fits (Nat.lt_of_not_le h) h0
    exact (Nat.min_eq_right (by omega)).symm

/-- **THE GUESS FROM THE WORDS.** `b` has `m + 2` words, `r` one more and is below `b * 2 ^ 64`; `s` brings the first 1 of `b` to the top. The guess from the windows is the digit or at most 2 larger. -/
theorem guess_words {b r : List (BitVec 64)} {m s : Nat} (hb : b.length = m + 2) (hr : r.length = m + 3) (hs : s < 64)
    (hn : 2 ^ 63 ≤ window s (b.getD (m + 1) 0#64).toNat (b.getD m 0#64).toNat) (hlt : natOfWords r < natOfWords b * 2 ^ 64) :
    let g := guessW (window s (r.getD (m + 2) 0#64).toNat (r.getD (m + 1) 0#64).toNat) (window s (r.getD (m + 1) 0#64).toNat (r.getD m 0#64).toNat % 2 ^ 64)
      (window s (b.getD (m + 1) 0#64).toNat (b.getD m 0#64).toNat)
    natOfWords r / natOfWords b ≤ g ∧ g ≤ natOfWords r / natOfWords b + 2 := by
  have hD : 0 < 2 ^ (64 * m) * 2 ^ (64 - s) := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hV := window_two b (s := s) hb
  have hU := window_three r hs hr
  rw [← hV] at hn
  have hB : 0 < natOfWords b := by
    rcases Nat.eq_zero_or_pos (natOfWords b) with h | h
    · rw [h] at hlt; omega
    · exact h
  have h := guess_bounds hB hD hlt hn
  rw [hU, hV] at h
  rw [hV] at hn
  intro g
  have hg : g = _ := guessW_eq (Nat.lt_of_lt_of_le (by decide) hn) (Nat.mod_lt _ (by decide))
  rw [hg]
  exact h

/-- **The windows' words**: the first of `r`'s is no larger than `b`'s, so it is a word. -/
theorem window_le {b r : List (BitVec 64)} {m s : Nat} (hb : b.length = m + 2) (hr : r.length = m + 3) (hs : s < 64) (hlt : natOfWords r < natOfWords b * 2 ^ 64) :
    window s (r.getD (m + 2) 0#64).toNat (r.getD (m + 1) 0#64).toNat ≤ window s (b.getD (m + 1) 0#64).toNat (b.getD m 0#64).toNat := by
  have hD : 0 < 2 ^ (64 * m) * 2 ^ (64 - s) := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hV := window_two b (s := s) hb
  have hU := window_three r hs hr
  generalize window s (r.getD (m + 2) 0#64).toNat (r.getD (m + 1) 0#64).toNat = u1 at hU ⊢
  generalize window s (r.getD (m + 1) 0#64).toNat (r.getD m 0#64).toNat % 2 ^ 64 = u0 at hU
  generalize window s (b.getD (m + 1) 0#64).toNat (b.getD m 0#64).toNat = v at hV ⊢
  generalize 2 ^ (64 * m) * 2 ^ (64 - s) = D at hD hV hU
  generalize natOfWords r = A at hlt hU
  generalize natOfWords b = B at hlt hV
  have h2 : B < (v + 1) * D := by
    have := Nat.lt_div_mul_add hD (a := B)
    rw [hV] at this; rw [Nat.add_mul, Nat.one_mul]; exact this
  have h3 : A < (v + 1) * 2 ^ 64 * D := by
    refine Nat.lt_trans hlt ?_
    rw [Nat.mul_right_comm]
    exact Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)
  have h4 : u1 * 2 ^ 64 + u0 < (v + 1) * 2 ^ 64 := by
    rw [← hU]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h3)
  have h5 : u1 * 2 ^ 64 < (v + 1) * 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h4
  exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right h5)

/-! ## The correction -/

/-- **What is left behind the pass**: `W` below `P`, the word above it `m` short of 0, for the guess `g`: `A - g * B = W - m * P`. -/
structure Left (A B P W g m : Nat) : Prop where
  lt : W < P
  eq : W + g * B = A + m * P

/-- The pass's result: the word above the `n` words is `x`, `c` comes to be taken from it; it cannot be more than `c`. -/
theorem Left.start {A B P W g x c L : Nat} (hP : B ≤ P) (hB : 0 < B) (hg : A / B ≤ g) (hA : A = L + x * P) (hW : W < P) (h : W + g * B = L + c * P) :
    x ≤ c ∧ Left A B P W g (c - x) := by
  have h1 : A < (A / B + 1) * B := by
    have := Nat.lt_div_mul_add hB (a := A)
    rw [Nat.add_mul, Nat.one_mul]; exact this
  have h2 : (A / B + 1) * B ≤ (g + 1) * B := Nat.mul_le_mul_right B (Nat.succ_le_succ hg)
  rw [Nat.add_mul g, Nat.one_mul] at h2
  have hx : x ≤ c := by
    refine Nat.le_of_not_lt fun h3 => ?_
    have h4 : (c + 1) * P ≤ x * P := Nat.mul_le_mul_right P h3
    rw [Nat.add_mul, Nat.one_mul] at h4
    omega
  refine ⟨hx, hW, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, c = x + m := ⟨c - x, by omega⟩
  rw [Nat.add_sub_cancel_left, h, hA, Nat.add_mul]; omega

/-- **The word above is 0 exactly where the guess is the digit**; then `W` is the remainder. -/
theorem Left.done {A B P W g : Nat} (hB : 0 < B) (hg : A / B ≤ g) (h : Left A B P W g 0) : g = A / B ∧ W = A % B := by
  have h1 := h.eq
  rw [Nat.zero_mul, Nat.add_zero] at h1
  have h2 : g ≤ A / B := by rw [Nat.le_div_iff_mul_le hB]; omega
  have h3 : g = A / B := Nat.le_antisymm h2 hg
  refine ⟨h3, ?_⟩
  have := Nat.div_add_mod A B
  rw [h3, Nat.mul_comm] at h1; omega

/-- Otherwise the guess is too large. -/
theorem Left.over {A B P W g m : Nat} (hB : 0 < B) (h : Left A B P W g (m + 1)) : A / B < g := by
  rw [Nat.div_lt_iff_lt_mul hB]
  have h1 := h.eq
  have h2 := h.lt
  rw [Nat.add_mul, Nat.one_mul] at h1; omega

/-- **`b` added back**: the guess is one less; the carry `k` goes to the word above. -/
theorem Left.back {A B P W W2 g m k : Nat} (h : Left A B P W g (m + 1)) (hg : 0 < g) (hW : W2 < P) (hk : k ≤ 1) (h2 : W2 + k * P = W + B) :
    Left A B P W2 (g - 1) (m + 1 - k) := by
  refine ⟨hW, ?_⟩
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  have h1 := h.eq
  rw [Nat.add_mul g', Nat.one_mul, Nat.add_mul, Nat.one_mul] at h1
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · rw [Nat.zero_mul] at h2; simp only [Nat.add_sub_cancel, Nat.sub_zero]; rw [Nat.add_mul, Nat.one_mul]; omega
  · rw [Nat.one_mul] at h2; simp only [Nat.add_sub_cancel]; omega

/-- The word above is at most 2 short. -/
theorem Left.le_two {A B P W g m : Nat} (hP : B ≤ P) (hg : g ≤ A / B + 2) (h : Left A B P W g m) : m ≤ 2 := by
  refine Nat.le_of_not_lt fun h3 => ?_
  have h1 := h.eq
  have h2 := h.lt
  have h4 : 3 * P ≤ m * P := Nat.mul_le_mul_right P h3
  have h5 : g * B ≤ (A / B + 2) * B := Nat.mul_le_mul_right B hg
  have h6 := Nat.div_mul_le_self A B
  rw [Nat.add_mul] at h5; omega

/-- The top word as the text has it: 0 where `m = 0`, not 0 where `m` is 1 or 2; the carry added to it. -/
theorem short_word {m : Nat} (h : m ≤ 2) : (-BitVec.ofNat 64 m = 0#64) ↔ m = 0 := by
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl <;> decide

/-- The carry added to it. -/
theorem short_back {m k : Nat} (hk : k ≤ 1) : -BitVec.ofNat 64 (m + 1) + BitVec.ofNat 64 k = -BitVec.ofNat 64 (m + 1 - k) := by
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · simp
  · rw [Nat.add_sub_cancel, BitVec.ofNat_add, BitVec.neg_add]
    show -BitVec.ofNat 64 m - 1#64 + 1#64 = _
    rw [BitVec.sub_add_cancel]

/-! ## The digits -/

/-- The words of 0. -/
theorem wordsOf_zero : ∀ n, wordsOf n 0 = List.replicate n 0#64
  | 0 => rfl
  | n + 1 => by rw [wordsOf, Nat.zero_div, wordsOf_zero n]; rfl

/-- Before a digit: the remainder with the next word is below `b * 2 ^ 64`. -/
theorem next_lt {R B : Nat} (w : BitVec 64) (h : R < B) : w.toNat + 2 ^ 64 * R < B * 2 ^ 64 := by
  have h1 := Nat.mul_le_mul_right (2 ^ 64) h
  have := w.isLt
  rw [Nat.succ_mul, Nat.mul_comm R] at h1; omega

/-- **Before the digit `i - 1`**: `Q` are the quotient's words from `i` on, `R` is the remainder of `a`'s words from `i` on, as long as `b`. -/
structure Digits (a b : List (BitVec 64)) (i : Nat) (Q R : List (BitVec 64)) : Prop where
  q : Q = wordsOf (a.length - i) (natOfWords (a.drop i) / natOfWords b)
  r : natOfWords R = natOfWords (a.drop i) % natOfWords b
  len : R.length = b.length

/-- **The start**: behind the top `b.length - 1` words of `a`. They are the first remainder, with a 0 on top; the digits above are 0. -/
theorem Digits.start {a b : List (BitVec 64)} (hc : Canonical b) {i : Nat} (hn : a.length - i + 1 = b.length) :
    Digits a b i (List.replicate (a.length - i) 0#64) (a.drop i ++ [0#64]) := by
  have hlt := natOfWords_lt_of_length_lt (a.drop i) b hc (by rw [List.length_drop]; omega)
  refine ⟨by rw [Nat.div_eq_of_lt hlt, wordsOf_zero], ?_, by rw [List.length_append, List.length_drop, List.length_singleton, hn]⟩
  rw [natOfWords_concat, Nat.mod_eq_of_lt hlt]; simp

/-- The next dividend: the remainder with the next word of `a` below it. -/
theorem Digits.next {a b Q R : List (BitVec 64)} {i : Nat} (hB : 0 < natOfWords b) (hi : i < a.length) (h : Digits a b (i + 1) Q R) :
    natOfWords (a.getD i 0#64 :: R) < natOfWords b * 2 ^ 64 ∧ natOfWords (a.drop i) % natOfWords b = natOfWords (a.getD i 0#64 :: R) % natOfWords b ∧
      wordsOf (a.length - i) (natOfWords (a.drop i) / natOfWords b) = BitVec.ofNat 64 (natOfWords (a.getD i 0#64 :: R) / natOfWords b) :: Q := by
  have e : natOfWords (a.getD i 0#64 :: R) = natOfWords (a.drop (i + 1)) % natOfWords b * 2 ^ 64 + (a.getD i 0#64).toNat := by
    rw [natOfWords_cons, h.r]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [natOfWords_cons]
    exact next_lt _ (by rw [h.r]; exact Nat.mod_lt _ hB)
  · rw [e]; exact divw_rem a hi
  · rw [e, h.q]; exact divw_step a hB hi

/-- **A DIGIT**: the guess whose word above is 0 is written in front, what is left is the next remainder. -/
theorem Digits.step {a b Q R W : List (BitVec 64)} {i g P : Nat} (hB : 0 < natOfWords b) (hi : i < a.length) (h : Digits a b (i + 1) Q R) (hW : W.length = b.length)
    (hg : natOfWords (a.getD i 0#64 :: R) / natOfWords b ≤ g) (hl : Left (natOfWords (a.getD i 0#64 :: R)) (natOfWords b) P (natOfWords W) g 0) :
    Digits a b i (BitVec.ofNat 64 g :: Q) W := by
  obtain ⟨-, h2, h3⟩ := h.next hB hi
  obtain ⟨e1, e2⟩ := hl.done hB hg
  exact ⟨by rw [h3, e1], by rw [e2, h2], hW⟩

/-- **The end**: the quotient and the remainder of the whole. -/
theorem Digits.done {a b Q R : List (BitVec 64)} (hB : 0 < natOfWords b) (h : Digits a b 0 Q R) :
    Q.length = a.length ∧ natOfWords Q = natOfWords a / natOfWords b ∧ natOfWords R = natOfWords a % natOfWords b := by
  have hq := h.q
  have hr := h.r
  rw [List.drop_zero, Nat.sub_zero] at hq
  rw [List.drop_zero] at hr
  exact ⟨by rw [hq, wordsOf_length], by rw [hq]; exact divw_end a hB, hr⟩

/-! ## The divisor's first 1 -/

/-- **The shift**: the top word's leading zeros. The window has its first bit set and is a word. -/
theorem shift_ok {x : BitVec 64} (y : BitVec 64) {s : Nat} (hs : s < 64) (h1 : 2 ^ 63 ≤ x.toNat * 2 ^ s) (h2 : x.toNat * 2 ^ s < 2 ^ 64) :
    2 ^ 63 ≤ window s x.toNat y.toNat ∧ window s x.toNat y.toNat < 2 ^ 64 := by
  have hy := y.isLt
  have hE : 0 < 2 ^ (64 - s) := Nat.two_pow_pos _
  have hp : 2 ^ 64 = 2 ^ (64 - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
  have e63 : 2 ^ 64 = 2 ^ 63 * 2 := rfl
  have hcut : window s x.toNat y.toNat = x.toNat * 2 ^ s + y.toNat / 2 ^ (64 - s) := by
    unfold window
    rw [hp, Nat.mul_left_comm, Nat.mul_add_div hE]
  have hu : y.toNat / 2 ^ (64 - s) < 2 ^ s := Nat.div_lt_of_lt_mul (by rw [← hp]; exact hy)
  rw [hcut]
  refine ⟨Nat.le_trans h1 (Nat.le_add_right _ _), ?_⟩
  rw [hp] at h2 ⊢
  have h3 : x.toNat < 2 ^ (64 - s) := Nat.lt_of_mul_lt_mul_right h2
  have h4 := Nat.mul_le_mul_right (2 ^ s) h3
  rw [Nat.succ_mul] at h4; omega

end ConLecheX86.F2.Prove.Nat.DivWords
