import ConLecheX86.F2.Prove.Nat.DivWords.Guess
import ConLecheX86.Prove.Nat.Mul
import ConLecheX86.Pilot.NatAdd

open Kraken.X64

namespace ConLecheX86.F2.Prove.Nat.DivWords

open ConLecheX86.Limbs ConLecheX86.Prove.Nat ConLecheX86.Pilot

/-! ## The pass -/

/-- What column `j` takes from the dividend's word: `b[j] * g + c`. -/
def passTerm (g : BitVec 64) (b : List (BitVec 64)) (c : BitVec 64) (j : Nat) : Nat := (b.getD j 0#64).toNat * g.toNat + c.toNat

/-- The words and the carry word after `j` columns of `U - g * b`. -/
def passLoop (g : BitVec 64) (U b : List (BitVec 64)) : Nat → List (BitVec 64) × BitVec 64
  | 0 => ([], 0#64)
  | j + 1 =>
    let p := passLoop g U b j
    let t := passTerm g b p.2 j
    (p.1 ++ [U.getD j 0#64 - BitVec.ofNat 64 t], BitVec.ofNat 64 (t / 2 ^ 64 + (decide ((U.getD j 0#64).toNat < t % 2 ^ 64)).toNat))

theorem passLoop_length (g : BitVec 64) (U b : List (BitVec 64)) : ∀ j, (passLoop g U b j).1.length = j
  | 0 => rfl
  | j + 1 => by simp only [passLoop, List.length_append, passLoop_length g U b j, List.length_singleton]

theorem passLoop_succ_fst (g : BitVec 64) (U b : List (BitVec 64)) (j : Nat) :
    (passLoop g U b (j + 1)).1 = (passLoop g U b j).1 ++ [U.getD j 0#64 - BitVec.ofNat 64 (passTerm g b (passLoop g U b j).2 j)] := rfl

theorem passLoop_succ_snd (g : BitVec 64) (U b : List (BitVec 64)) (j : Nat) :
    (passLoop g U b (j + 1)).2 = BitVec.ofNat 64 (passTerm g b (passLoop g U b j).2 j / 2 ^ 64 +
      (decide ((U.getD j 0#64).toNat < passTerm g b (passLoop g U b j).2 j % 2 ^ 64)).toNat) := rfl

/-- The product and a carry word fit two words, with a high word that has room for the borrow. -/
theorem term_split (x g c u : BitVec 64) :
    (x.toNat * g.toNat + c.toNat) / 2 ^ 64 + (decide (u.toNat < (x.toNat * g.toNat + c.toNat) % 2 ^ 64)).toNat < 2 ^ 64 := by
  have hx := x.isLt; have hg := g.isLt; have hc := c.isLt; have hu := u.isLt
  have hP : x.toNat * g.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (2 ^ 64 - 1) * (2 ^ 64 - 1) = 2 ^ 128 - 2 ^ 65 + 1 := by decide
  rw [h2] at hP
  generalize x.toNat * g.toNat = P at hP ⊢
  by_cases h : u.toNat < (P + c.toNat) % 2 ^ 64
  · simp only [h, decide_true, Bool.toNat_true]; omega
  · simp only [h, decide_false, Bool.toNat_false]; omega

/-- One column, in numbers. -/
theorem pass_word (u : BitVec 64) (t : Nat) (ht : t / 2 ^ 64 + (decide (u.toNat < t % 2 ^ 64)).toNat < 2 ^ 64) :
    (u - BitVec.ofNat 64 t).toNat + t = u.toNat + (BitVec.ofNat 64 (t / 2 ^ 64 + (decide (u.toNat < t % 2 ^ 64)).toNat)).toNat * 2 ^ 64 := by
  have hu := u.isLt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht, BitVec.toNat_sub, BitVec.toNat_ofNat]
  by_cases h : u.toNat < t % 2 ^ 64
  · simp only [h, decide_true, Bool.toNat_true]; omega
  · simp only [h, decide_false, Bool.toNat_false]; omega

/-- A column at its place `P`. -/
theorem pass_place {P W G T d x g c u c' : Nat} (ih : W + g * G = T + c * P) (hw : d + (x * g + c) = u + c' * 2 ^ 64) :
    W + P * d + g * (G + P * x) = T + P * u + c' * (P * 2 ^ 64) := by
  have e : P * (d + (x * g + c)) = P * (u + c' * 2 ^ 64) := by rw [hw]
  grind

/-- **The value of the pass**: the words left and `g` times the divisor's words are the dividend's words and the carry word above them. -/
theorem passLoop_value (g : BitVec 64) (U b : List (BitVec 64)) : ∀ j,
    natOfWords (passLoop g U b j).1 + g.toNat * natOfWords (b.take j) = natOfWords (U.take j) + (passLoop g U b j).2.toNat * 2 ^ (64 * j)
  | 0 => by simp [passLoop]
  | j + 1 => by
    have ih := passLoop_value g U b j
    rw [passLoop_succ_fst, passLoop_succ_snd, natOfWords_concat, passLoop_length, natOfWords_take_succ, natOfWords_take_succ,
      show 2 ^ (64 * (j + 1)) = 2 ^ (64 * j) * 2 ^ 64 by rw [Nat.mul_add 64, Nat.mul_one, Nat.pow_add]]
    exact pass_place ih (pass_word (U.getD j 0#64) _ (term_split (b.getD j 0#64) g (passLoop g U b j).2 (U.getD j 0#64)))

/-- **THE PASS WHOLE**, over the `n` words of `b`: the words `W` below `2^(64 n)`, the word above `U[n]` less the carry word `c`: what `Left.start` asks. -/
theorem pass_end (g : BitVec 64) (U b : List (BitVec 64)) {n : Nat} (hb : b.length = n) (hU : U.length = n + 1) :
    (passLoop g U b n).1.length = n ∧ natOfWords (passLoop g U b n).1 < 2 ^ (64 * n) ∧
      natOfWords (passLoop g U b n).1 + g.toNat * natOfWords b = natOfWords (U.take n) + (passLoop g U b n).2.toNat * 2 ^ (64 * n) ∧
      natOfWords U = natOfWords (U.take n) + (U.getD n 0#64).toNat * 2 ^ (64 * n) := by
  have hl := passLoop_length g U b n
  have hlt := natOfWords_lt (passLoop g U b n).1
  rw [hl] at hlt
  have hv := passLoop_value g U b n
  rw [natOfWords_take_of_le b (by omega)] at hv
  exact ⟨hl, hlt, hv, by rw [natOfWords_top U hU, Nat.mul_comm (2 ^ (64 * n))]⟩

/-- The word above, as `subq` leaves it: 0 less the digits by which the guess is too large. -/
theorem pass_top {x c : BitVec 64} (h : x.toNat ≤ c.toNat) : x - c = -BitVec.ofNat 64 (c.toNat - x.toNat) := by
  have hx := x.isLt; have hc := c.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_neg, BitVec.toNat_ofNat]
  omega

/-- **THE ADD-BACK WHOLE**: the words and the carry of `W + b`, as `Left.back` asks. -/
theorem back_end (W b : List (BitVec 64)) {n : Nat} (hb : b.length = n) (hW : W.length = n) :
    (addLoop W b n).1.length = n ∧ natOfWords (addLoop W b n).1 < 2 ^ (64 * n) ∧ (addLoop W b n).2.toNat ≤ 1 ∧
      natOfWords (addLoop W b n).1 + (addLoop W b n).2.toNat * 2 ^ (64 * n) = natOfWords W + natOfWords b := by
  have hl := addLoop_length W b n
  have hlt := natOfWords_lt (addLoop W b n).1
  rw [hl] at hlt
  have hv := addLoop_value W b n
  rw [natOfWords_take_of_le W (by omega), natOfWords_take_of_le b (by omega)] at hv
  exact ⟨hl, hlt, Bool.toNat_le _, hv⟩

/-! ## One digit: the state between the pass and the add-backs -/

/-- **Behind the pass, before each add-back**: the words `W` of the remainder's buffer, the word `x = -m` above them, the guess `g`, at most 2 too large. -/
structure Mid (U b W : List (BitVec 64)) (g x : BitVec 64) (m : Nat) : Prop where
  len : W.length = b.length
  ge : natOfWords U / natOfWords b ≤ g.toNat
  near : g.toNat ≤ natOfWords U / natOfWords b + 2
  top : x = -BitVec.ofNat 64 m
  two : m ≤ 2
  left : Left (natOfWords U) (natOfWords b) (2 ^ (64 * b.length)) (natOfWords W) g.toNat m

theorem Mid.start {U b : List (BitVec 64)} {g : BitVec 64} (hB : 0 < natOfWords b) (hU : U.length = b.length + 1) (hg : natOfWords U / natOfWords b ≤ g.toNat)
    (hg2 : g.toNat ≤ natOfWords U / natOfWords b + 2) :
    ∃ m, Mid U b (passLoop g U b b.length).1 g (U.getD b.length 0#64 - (passLoop g U b b.length).2) m := by
  obtain ⟨hl, hlt, hv, hA⟩ := pass_end g U b rfl hU
  have hBP := Nat.le_of_lt (natOfWords_lt b)
  obtain ⟨hx, hL⟩ := Left.start hBP hB hg hA hlt hv
  exact ⟨_, hl, hg, hg2, pass_top hx, hL.le_two hBP hg2, hL⟩

/-- **The word above is not 0**: `b` is added back, its carry goes to the word above, the guess is one less (the loop's measure: at most twice, `ge` and `near`). -/
theorem Mid.back {U b W : List (BitVec 64)} {g x : BitVec 64} {m : Nat} (hB : 0 < natOfWords b) (h : Mid U b W g x m) (hx : x ≠ 0#64) :
    Mid U b (addLoop W b b.length).1 (g - 1#64) (x + BitVec.ofNat 64 (addLoop W b b.length).2.toNat) (m - (addLoop W b b.length).2.toNat) ∧
      (g - 1#64).toNat + 1 = g.toNat := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := by
    refine ⟨m - 1, ?_⟩
    have : m ≠ 0 := fun h0 => hx (h.top.trans ((short_word h.two).mpr h0))
    omega
  have hov := h.left.over hB
  have hg0 : 0 < g.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hov
  have hnear := h.near
  obtain ⟨hl, hlt, hk, hv⟩ := back_end W b rfl h.len
  have hg1 : (g - 1#64).toNat = g.toNat - 1 := by
    have := g.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hL := h.left.back (by omega) hlt hk hv
  refine ⟨⟨hl, by rw [hg1]; omega, by rw [hg1]; omega, ?_, Nat.le_trans (Nat.sub_le _ _) h.two, by rw [hg1]; exact hL⟩, by omega⟩
  rw [h.top]; exact short_back hk

/-! ## A column in the machine's words -/

/-- The word of a column: `addq` leaves the source plus what was there, `subq` takes it from the dividend's word. -/
theorem pass_lo (bj g c u : BitVec 64) : u - (c + bj * g) = u - BitVec.ofNat 64 (bj.toNat * g.toNat + c.toNat) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- The next carry word: the product's high word, the carry of `addq`, the borrow of `subq`. -/
theorem pass_hi (bj g c u : BitVec 64) :
    BitVec.ofInt 64 ((bj.unsigned * g.unsigned) >>> 64) + BitVec.ofNat 64 (decide (18446744073709551616 ≤ c.toNat + (bj * g).toNat)).toNat +
        BitVec.ofNat 64 (u.ult (c + bj * g)).toNat =
      BitVec.ofNat 64 ((bj.toNat * g.toNat + c.toNat) / 2 ^ 64 + (decide (u.toNat < (bj.toNat * g.toNat + c.toNat) % 2 ^ 64)).toNat) := by
  rw [X86WP.mul_hi_eq]
  have hx := bj.isLt; have hy := g.isLt; have hc := c.isLt
  have hP : bj.toNat * g.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (2 ^ 64 - 1) * (2 ^ 64 - 1) = 2 ^ 128 - 2 ^ 65 + 1 := by decide
  rw [h2] at hP
  have hm : (bj * g).toNat = bj.toNat * g.toNat % 2 ^ 64 := BitVec.toNat_mul bj g
  have hs : (c + bj * g).toNat = (bj.toNat * g.toNat + c.toNat) % 2 ^ 64 := by rw [BitVec.toNat_add, hm]; omega
  rw [BitVec.ult_eq_decide, hs, hm]
  generalize (decide (u.toNat < (bj.toNat * g.toNat + c.toNat) % 2 ^ 64)).toNat = β
  generalize bj.toNat * g.toNat = P at hP ⊢
  apply BitVec.eq_of_toNat_eq
  have hdm := Nat.div_add_mod P (2 ^ 64)
  by_cases c1 : 18446744073709551616 ≤ c.toNat + P % 2 ^ 64 <;>
  simp only [c1, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false, BitVec.toNat_add, BitVec.toNat_ofNat] <;>
  omega

end ConLecheX86.F2.Prove.Nat.DivWords
