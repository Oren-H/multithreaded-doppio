namespace ConLecheX86

/-- The number a list of 64-bit words reads as, least significant word first. -/
def natOfWords : List (BitVec 64) → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 64 * natOfWords ws

@[simp] theorem natOfWords_nil : natOfWords [] = 0 := rfl

@[simp] theorem natOfWords_cons (w : BitVec 64) (ws : List (BitVec 64)) :
    natOfWords (w :: ws) = w.toNat + 2 ^ 64 * natOfWords ws := rfl

theorem natOfWords_append (l₁ l₂ : List (BitVec 64)) :
    natOfWords (l₁ ++ l₂) = natOfWords l₁ + 2 ^ (64 * l₁.length) * natOfWords l₂ := by
  induction l₁ with
  | nil => simp only [List.nil_append, natOfWords_nil, List.length_nil, Nat.mul_zero, Nat.pow_zero,
      Nat.one_mul, Nat.zero_add]
  | cons w ws ih =>
    simp only [List.cons_append, natOfWords_cons, ih, List.length_cons]
    rw [Nat.mul_add 64, Nat.mul_one, Nat.pow_add, Nat.mul_add, Nat.mul_comm (2 ^ (64 * ws.length)) (2 ^ 64),
      Nat.mul_assoc]
    omega

theorem natOfWords_concat (l : List (BitVec 64)) (w : BitVec 64) :
    natOfWords (l ++ [w]) = natOfWords l + 2 ^ (64 * l.length) * w.toNat := by
  rw [natOfWords_append]; simp only [natOfWords_cons, natOfWords_nil, Nat.mul_zero, Nat.add_zero]

/-- A list of `n` words reads as a number below `2^(64 n)`. -/
theorem natOfWords_lt (l : List (BitVec 64)) : natOfWords l < 2 ^ (64 * l.length) := by
  induction l with
  | nil => simp only [natOfWords_nil, List.length_nil, Nat.mul_zero, Nat.pow_zero]; omega
  | cons w ws ih =>
    simp only [natOfWords_cons, List.length_cons]
    rw [Nat.mul_add 64, Nat.mul_one, Nat.pow_add]
    have hw := w.isLt
    have h1 : 2 ^ 64 * natOfWords ws + 2 ^ 64 ≤ 2 ^ 64 * 2 ^ (64 * ws.length) := by
      have := Nat.mul_le_mul_left (2 ^ 64) (Nat.succ_le_of_lt ih)
      rw [Nat.mul_succ] at this; exact this
    rw [Nat.mul_comm (2 ^ (64 * ws.length)) (2 ^ 64)]
    omega

/-- Taking one more word adds that word (or nothing past the end) at its place. -/
theorem natOfWords_take_succ (l : List (BitVec 64)) (i : Nat) :
    natOfWords (l.take (i + 1)) = natOfWords (l.take i) + 2 ^ (64 * i) * (l.getD i 0#64).toNat := by
  by_cases hi : i < l.length
  · rw [List.take_add_one, List.getElem?_eq_getElem hi]
    simp only [Option.toList_some]
    rw [natOfWords_concat, List.length_take_of_le (Nat.le_of_lt hi)]
    simp [List.getD, List.getElem?_eq_getElem hi]
  · have hle : l.length ≤ i := Nat.le_of_not_lt hi
    rw [List.take_of_length_le hle, List.take_of_length_le (by omega)]
    simp [List.getD, List.getElem?_eq_none hle]

theorem natOfWords_take_of_le (l : List (BitVec 64)) {i : Nat} (h : l.length ≤ i) :
    natOfWords (l.take i) = natOfWords l := by
  rw [List.take_of_length_le h]

/-- The canonical form: empty, or the top word is not zero. -/
def Canonical (l : List (BitVec 64)) : Prop := l = [] ∨ l.getLast? ≠ some 0#64

/-- One step of the addition loop, in numbers: with the invariant at word `i` and the sum `s` of the two words and
the carry, the prefix extended by `s mod 2^64` and the new carry `s / 2^64` keep the invariant at `i + 1`. -/
theorem add_step (p a b : List (BitVec 64)) (i c : Nat) (hp : p.length = i)
    (hinv : natOfWords p + c * 2 ^ (64 * i) = natOfWords (a.take i) + natOfWords (b.take i)) :
    let s := (a.getD i 0#64).toNat + (b.getD i 0#64).toNat + c
    natOfWords (p ++ [BitVec.ofNat 64 s]) + (s / 2 ^ 64) * 2 ^ (64 * (i + 1)) =
      natOfWords (a.take (i + 1)) + natOfWords (b.take (i + 1)) := by
  intro s
  rw [natOfWords_concat, natOfWords_take_succ, natOfWords_take_succ, hp, BitVec.toNat_ofNat]
  have hdiv := Nat.div_add_mod s (2 ^ 64)
  have hpow : 2 ^ (64 * (i + 1)) = 2 ^ (64 * i) * 2 ^ 64 := by
    rw [Nat.mul_add 64, Nat.mul_one, Nat.pow_add]
  rw [hpow]
  have key : 2 ^ (64 * i) * (s % 2 ^ 64) + s / 2 ^ 64 * (2 ^ (64 * i) * 2 ^ 64) = 2 ^ (64 * i) * s := by
    have e : s / 2 ^ 64 * (2 ^ (64 * i) * 2 ^ 64) = 2 ^ (64 * i) * (2 ^ 64 * (s / 2 ^ 64)) := by
      rw [Nat.mul_comm (2 ^ (64 * i)) (2 ^ 64), Nat.mul_comm (s / 2 ^ 64), Nat.mul_assoc,
        Nat.mul_left_comm]
    rw [e, ← Nat.mul_add, Nat.add_comm, hdiv]
  have hs : s = (a.getD i 0#64).toNat + (b.getD i 0#64).toNat + c := rfl
  have e2 : 2 ^ (64 * i) * s = 2 ^ (64 * i) * (a.getD i 0#64).toNat + 2 ^ (64 * i) * (b.getD i 0#64).toNat +
      c * 2 ^ (64 * i) := by
    rw [hs, Nat.mul_add, Nat.mul_add, Nat.mul_comm c]
  omega

/-- A canonical nonempty list reads as at least `2^(64 (len - 1))`: its top word is not 0. -/
theorem natOfWords_ge_of_canonical (l : List (BitVec 64)) (hc : Canonical l) (hne : l ≠ []) :
    2 ^ (64 * (l.length - 1)) ≤ natOfWords l := by
  have hsplit := List.dropLast_concat_getLast hne
  have hw : l.getLast hne ≠ 0#64 := by
    intro h0
    rcases hc with h | h
    · exact hne h
    · exact h (by rw [List.getLast?_eq_some_getLast hne, h0])
  have hw1 : 1 ≤ (l.getLast hne).toNat := by
    rcases Nat.eq_zero_or_pos (l.getLast hne).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) hw
    · exact h
  have hlen : l.length - 1 = l.dropLast.length := by rw [List.length_dropLast]
  rw [← hsplit, natOfWords_concat, List.length_append, List.length_singleton, Nat.add_sub_cancel]
  have := Nat.mul_le_mul_left (2 ^ (64 * l.dropLast.length)) hw1
  rw [Nat.mul_one] at this
  omega

/-- A list whose value reaches `2^(64 (len - 1))` is canonical: a top word 0 would keep it below. -/
theorem canonical_of_ge (l : List (BitVec 64)) (h : l = [] ∨ 2 ^ (64 * (l.length - 1)) ≤ natOfWords l) :
    Canonical l := by
  rcases h with h | h
  · exact Or.inl h
  · by_cases hne : l = []
    · exact Or.inl hne
    · refine Or.inr fun hlast => ?_
      have hsplit := List.dropLast_concat_getLast hne
      have h0 : l.getLast hne = 0#64 := by
        rw [List.getLast?_eq_some_getLast hne] at hlast; exact Option.some.inj hlast
      have hv : natOfWords l = natOfWords l.dropLast := by
        conv => lhs; rw [← hsplit]
        rw [natOfWords_concat, h0]; simp
      have hlt := natOfWords_lt l.dropLast
      have hlen : l.length - 1 = l.dropLast.length := by rw [List.length_dropLast]
      rw [hlen, hv] at h
      omega

end ConLecheX86
