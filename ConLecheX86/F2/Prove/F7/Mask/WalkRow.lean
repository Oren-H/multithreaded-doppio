import ConLecheX86.F2.Prove.F7.Mask.WalkMem

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Link ConLecheX86.Link.Head
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Mask

def rowN (row : List Nat) : Nat := row.foldr (fun j n => j + 16 * n) 0

theorem rowW_eq (row : List Nat) : rowW row = rowN row + row.length * 2 ^ 24 := rfl

theorem rowN_append (row : List Nat) (j : Nat) : rowN (row ++ [j]) = rowN row + j * 16 ^ row.length := by
  induction row with
  | nil => simp [rowN]
  | cons i r ih =>
    have e : rowN (i :: r) = i + 16 * rowN r := rfl
    have e' : rowN (i :: r ++ [j]) = i + 16 * rowN (r ++ [j]) := rfl
    rw [e, e', ih, List.length_cons, Nat.pow_succ, Nat.mul_add, ← Nat.mul_assoc j, Nat.mul_comm (j * 16 ^ r.length) 16, Nat.add_assoc]

theorem rowN_lt {row : List Nat} (h : ∀ j ∈ row, j < 16) : rowN row < 16 ^ row.length := by
  induction row with
  | nil => simp [rowN]
  | cons i r ih =>
    have h1 := h i (List.mem_cons_self ..)
    have h2 := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    have e : rowN (i :: r) = i + 16 * rowN r := rfl
    rw [e, List.length_cons, Nat.pow_succ]; omega

theorem rowSet_append (row : List Nat) (j : Nat) : rowSet (row ++ [j]) = rowSet row + 2 ^ j := by
  simp [rowSet]

theorem rowSet_cons (i : Nat) (r : List Nat) : rowSet (i :: r) = 2 ^ i + rowSet r := by simp [rowSet]

/-- A power of two that does not stand in a number, added: its bit is set, the others stay. -/
theorem testBit_add_pow {n i : Nat} (h : n.testBit i = false) (j : Nat) : (2 ^ i + n).testBit j = (decide (i = j) || n.testBit j) := by
  have e : 2 ^ i + n = 2 ^ i ||| n := by
    have h1 : n = 2 ^ (i + 1) * (n / 2 ^ (i + 1)) + n % 2 ^ i := by
      have h2 := Nat.div_add_mod n (2 ^ (i + 1))
      have h3 : n % 2 ^ (i + 1) = n % 2 ^ i := by
        rw [Nat.testBit_eq_decide_div_mod_eq] at h
        have h0 := of_decide_eq_false h
        rw [Nat.mod_pow_succ, show n / 2 ^ i % 2 = 0 by omega, Nat.mul_zero, Nat.add_zero]
      rw [h3] at h2; exact h2.symm
    have hlt : n % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
    apply Nat.eq_of_testBit_eq
    intro k
    have h4 : 2 ^ i + n = 2 ^ (i + 1) * (n / 2 ^ (i + 1)) + (2 ^ i + n % 2 ^ i) := by omega
    have h5 : 2 ^ i + n % 2 ^ i < 2 ^ (i + 1) := by rw [Nat.pow_succ]; omega
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hk : k < i + 1
    · rw [h4, Nat.testBit_two_pow_mul_add _ h5, ite_eq_left hk]
      by_cases hk2 : k = i
      · subst hk2
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]; simp
      · have : k < i := by omega
        rw [Nat.testBit_two_pow_add_gt this]
        rw [Nat.testBit_mod_two_pow]
        simp [this, show ¬ i = k by omega]
    · rw [h4, Nat.testBit_two_pow_mul_add _ h5, ite_eq_right hk]
      conv => rhs; rw [h1]
      rw [Nat.testBit_two_pow_mul_add _ (by rw [Nat.pow_succ]; omega), ite_eq_right hk]
      simp [show ¬ i = k by omega]
  rw [e, Nat.testBit_or, Nat.testBit_two_pow]

theorem rowSet_bit {row : List Nat} (h : row.Nodup) (j : Nat) : (rowSet row).testBit j = decide (j ∈ row) := by
  induction row generalizing j with
  | nil => simp [rowSet]
  | cons i r ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    rw [rowSet_cons, testBit_add_pow (by rw [ih h2]; exact decide_eq_false h1), ih h2]
    by_cases e : i = j
    · subst e; simp
    · have : ¬ j = i := fun h => e h.symm
      simp [e, this]

theorem rowSet_lt {row : List Nat} (h : row.Nodup) (hj : ∀ j ∈ row, j < 16) : rowSet row < 2 ^ 16 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [rowSet_bit h]
  exact decide_eq_false fun hm => by have := hj i hm; omega

/-- The row's word. -/
def rowWord (row : List Nat) : BitVec 64 := BitVec.ofNat 64 (rowW row + 2 ^ 32 * rowSet row)

section
variable {M : Nat} {row : List Nat} (h : RowOK M row) (hM : M ≤ 16)
include h hM

theorem rowW_lt : rowN row < 2 ^ 24 ∧ row.length ≤ 6 ∧ rowSet row < 2 ^ 16 := by
  obtain ⟨h1, h2, h3⟩ := h
  have h2' : row.length ≤ 6 := h2
  refine ⟨?_, h2', rowSet_lt h1 fun j hj => by have := h3 j hj; omega⟩
  have h4 := rowN_lt (row := row) fun j hj => by have := h3 j hj; omega
  have h5 : 16 ^ row.length ≤ 16 ^ 6 := Nat.pow_le_pow_right (by decide) h2'
  have h6 : (16 : Nat) ^ 6 = 2 ^ 24 := by decide
  omega

theorem rowWord_toNat : (rowWord row).toNat = rowN row + row.length * 2 ^ 24 + 2 ^ 32 * rowSet row := by
  obtain ⟨h1, h2, h3⟩ := rowW_lt h hM
  rw [rowWord, BitVec.toNat_ofNat, rowW_eq]; omega

/-- The row's high half. -/
theorem rowWord_hi : (rowWord row >>> 32).toNat = rowSet row := by
  obtain ⟨h1, h2, h3⟩ := rowW_lt h hM
  rw [BitVec.toNat_ushiftRight, rowWord_toNat h hM, Nat.shiftRight_eq_div_pow]; omega

/-- The count. -/
theorem rowWord_len : (BitVec.setWidth 32 (rowWord row) >>> 24).toNat = row.length := by
  obtain ⟨h1, h2, h3⟩ := rowW_lt h hM
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, rowWord_toNat h hM, Nat.shiftRight_eq_div_pow]; omega

/-- `testl`: the bit of the argument `j`, beside its number, in the row's high half. -/
theorem row_test {j : Nat} (hj : j < 16) {e : BitVec 32} (he : e.toNat = j * 2 ^ 16 + 2 ^ j) :
    (BitVec.setWidth 32 (rowWord row >>> 32) &&& e = 0#32 ↔ j ∉ row) ∧ (e &&& BitVec.setWidth 32 (rowWord row >>> 32) = 0#32 ↔ j ∉ row) := by
  obtain ⟨h1, h2, h3⟩ := rowW_lt h hM
  have hp : 2 ^ j < 2 ^ 16 := Nat.pow_lt_pow_right (by decide) hj
  have key : rowSet row &&& e.toNat = if j ∈ row then 2 ^ j else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, he, rowSet_bit h.1]
    by_cases hi : i < 16
    · rw [show j * 2 ^ 16 + 2 ^ j = 2 ^ 16 * j + 2 ^ j by omega, Nat.testBit_two_pow_mul_add _ hp, ite_eq_left hi, Nat.testBit_two_pow]
      by_cases e1 : j = i
      · subst e1
        by_cases hm : j ∈ row <;> simp [hm, Nat.testBit_two_pow]
      · by_cases hm : j ∈ row <;> simp [hm, e1, Nat.testBit_two_pow]
    · have h4 : i ∉ row := fun hm => by have := h.2.2 i hm; omega
      have h5 : ¬ j = i := by omega
      by_cases hm : j ∈ row <;> simp [hm, h4, h5, Nat.testBit_two_pow]
  have key2 : (BitVec.setWidth 32 (rowWord row >>> 32) &&& e).toNat = if j ∈ row then 2 ^ j else 0 := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, rowWord_hi h hM, Nat.mod_eq_of_lt (by omega), key]
  have key3 : BitVec.setWidth 32 (rowWord row >>> 32) &&& e = 0#32 ↔ j ∉ row := by
    constructor
    · intro h0 hm
      rw [h0, ite_eq_left hm] at key2
      have := Nat.two_pow_pos j
      have h6 : (0#32 : BitVec 32).toNat = 0 := rfl
      omega
    · intro hm
      rw [ite_eq_right hm] at key2
      exact BitVec.eq_of_toNat_eq key2
  exact ⟨key3, by rw [BitVec.and_comm]; exact key3⟩

/-- One number more. -/
theorem rowOK_note {j : Nat} (hj : j < M) (hn : j ∉ row) (hl : row.length ≠ maskRow) : RowOK M (row ++ [j]) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨h1, by simp, fun a ha b hb => by rw [List.mem_singleton] at hb; subst hb; exact fun e => hn (e ▸ ha)⟩
  · rw [List.length_append, List.length_singleton]; omega
  · intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · exact h3 i hi
    · rw [List.mem_singleton] at hi; omega

end

def noteE (y : BitVec 64) (e : BitVec 32) : BitVec 64 :=
  BitVec.setWidth 64 (e &&& 65535#32) <<< 32 +
    (y + BitVec.setWidth 64 (e >>> 16) <<<
      ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 y >>> 24 + BitVec.setWidth 32 y >>> 24 + (BitVec.setWidth 32 y >>> 24 + BitVec.setWidth 32 y >>> 24)))).toNat &&& 63) +
      16777216#64)

theorem row_note {M : Nat} {row : List Nat} (h : RowOK M row) (hM : M ≤ 16) {j : Nat} (hj : j < M) (hn : j ∉ row) (hl : row.length ≠ maskRow) {e : BitVec 32}
    (he : e.toNat = j * 2 ^ 16 + 2 ^ j) : noteE (rowWord row) e = rowWord (row ++ [j]) := by
  obtain ⟨h1, h2, h3⟩ := rowW_lt h hM
  have hl' : row.length ≠ 6 := hl
  have hp : 2 ^ j < 2 ^ 16 := Nat.pow_lt_pow_right (by decide) (by omega)
  have h16 : 16 ^ row.length ≤ 16 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
  have h165 : (16 : Nat) ^ 5 = 1048576 := by decide
  have hm : j * 16 ^ row.length ≤ 15 * 1048576 := Nat.mul_le_mul (by omega) (by omega)
  have hsh : (BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (rowWord row) >>> 24 + BitVec.setWidth 32 (rowWord row) >>> 24 +
      (BitVec.setWidth 32 (rowWord row) >>> 24 + BitVec.setWidth 32 (rowWord row) >>> 24)))).toNat &&& 63 = 4 * row.length := by
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add, rowWord_len h hM,
      Nat.shiftRight_zero]
    omega
  have hrow := rowOK_note h hM hj hn hl
  have halves : (j * 2 ^ 16 + 2 ^ j) / 2 ^ 16 % 2 ^ 64 = j ∧ (j * 2 ^ 16 + 2 ^ j) % 2 ^ 16 % 2 ^ 64 = 2 ^ j := by
    generalize 2 ^ j = b at hp ⊢
    omega
  apply BitVec.eq_of_toNat_eq
  rw [rowWord_toNat hrow hM, rowN_append, rowSet_append, List.length_append, List.length_singleton]
  unfold noteE
  rw [hsh, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_ushiftRight, he, rowWord_toNat h hM, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, show (65535#32).toNat = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, show (2 : Nat) ^ (4 * row.length) = 16 ^ row.length by rw [Nat.pow_mul],
    halves.1, halves.2, show (16777216#64).toNat = 16777216 from rfl]
  generalize j * 16 ^ row.length = a at hm ⊢
  generalize 2 ^ j = b at hp ⊢
  generalize rowN row = c at h1 ⊢
  generalize rowSet row = d at h3 ⊢
  omega

/-- An open argument's number and its bit, beside each other. -/
theorem holeW_env (j : Nat) (hj : j < 16) : (BitVec.setWidth 32 (holeW j >>> 32) &&& 2147483647#32).toNat = j * 2 ^ 16 + 2 ^ j := by
  refine lt16 (P := fun j => (BitVec.setWidth 32 (holeW j >>> 32) &&& 2147483647#32).toNat = j * 2 ^ 16 + 2 ^ j) ?_ j hj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## The model over the questions -/

variable {go : Handle → List MV → MW → RM (Bool × MW)} {w : MW} {Q : List MV} {j : Nat} {t : Handle} {V : List MV}

theorem ask_in (h : j ∈ w.row) : maskAsk go (.hole j :: Q) w = maskAsk go Q w := by rw [maskAsk, ite_eq_left h]

theorem ask_full (h : j ∉ w.row) (hl : w.row.length = maskRow) : maskAsk go (.hole j :: Q) w = pure (false, w) := by rw [maskAsk, ite_eq_right h, ite_eq_left hl]

theorem ask_note (h : j ∉ w.row) (hl : w.row.length ≠ maskRow) : maskAsk go (.hole j :: Q) w = maskAsk go Q { w with row := w.row ++ [j] } := by
  rw [maskAsk, ite_eq_right h, ite_eq_right hl]

end ConLecheX86.F2.Prove.F7.Mask
