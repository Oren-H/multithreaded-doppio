import ConLecheX86.Prove.Store.GenView

namespace ConLecheX86.Prove.Store

/-! ## The payload words -/

theorem chunk8_nil : chunk8 [] = [] := by
  rw [chunk8]; simp

theorem chunk8_ne_nil (bs : List UInt8) (h : bs ≠ []) :
    chunk8 bs = BitVec.ofNat 64 (leNat (bs.take 8)) :: chunk8 (bs.drop 8) := by
  rw [chunk8]; simp [h]

theorem leNat_lt (l : List UInt8) : leNat l < 256 ^ l.length := by
  induction l with
  | nil => simp [leNat]
  | cons b bs ih =>
    have hb := b.toNat_lt
    simp only [leNat, List.length_cons, Nat.pow_succ]
    have : 256 ^ bs.length * 256 = 256 * 256 ^ bs.length := Nat.mul_comm _ _
    omega

theorem leNat_byte (l : List UInt8) (o : Nat) (ho : o < l.length) :
    leNat l / 256 ^ o % 256 = (l[o]'ho).toNat := by
  induction l generalizing o with
  | nil => simp at ho
  | cons b bs ih =>
    have hb := b.toNat_lt
    cases o with
    | zero =>
      simp only [leNat, Nat.pow_zero, Nat.div_one, List.getElem_cons_zero]
      omega
    | succ o =>
      have ho' : o < bs.length := by simp at ho; omega
      simp only [leNat, List.getElem_cons_succ]
      rw [← ih o ho', Nat.pow_succ, Nat.mul_comm (256 ^ o) 256, ← Nat.div_div_eq_div_mul]
      congr 2
      omega

theorem leNat_take8_lt (bs : List UInt8) : leNat (bs.take 8) < 2 ^ 64 := by
  have h1 := leNat_lt (bs.take 8)
  have h2 : (bs.take 8).length ≤ 8 := List.length_take_le 8 bs
  have h3 : 256 ^ (bs.take 8).length ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) h2
  have h4 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  omega

theorem word_byte (N o : Nat) (hN : N < 2 ^ 64) :
    ((BitVec.ofNat 64 N >>> (8 * o)).setWidth 8).toNat = N / 256 ^ o % 256 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hN, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

/-- Byte `j` of the packed words is byte `j` of the list. -/
theorem chunk8_byte (bs : List UInt8) (j : Nat) (hj : j < bs.length) :
    ((((chunk8 bs).getD (j / 8) 0#64) >>> (8 * (j % 8))).setWidth 8).toNat = (bs[j]'hj).toNat := by
  induction j using Nat.strongRecOn generalizing bs with
  | _ j ih =>
    have hne : bs ≠ [] := by
      intro h; subst h; simp at hj
    rw [chunk8_ne_nil bs hne]
    by_cases h8 : j < 8
    · have hd : j / 8 = 0 := Nat.div_eq_of_lt h8
      have hm : j % 8 = j := Nat.mod_eq_of_lt h8
      rw [hd, hm, List.getD_cons_zero, word_byte _ _ (leNat_take8_lt bs)]
      have hjt : j < (bs.take 8).length := by simp; omega
      rw [leNat_byte _ _ hjt, List.getElem_take]
    · have hd : j / 8 = (j - 8) / 8 + 1 := by omega
      have hm : j % 8 = (j - 8) % 8 := by omega
      have hj' : j - 8 < (bs.drop 8).length := by simp; omega
      rw [hd, hm, List.getD_cons_succ, ih (j - 8) (by omega) (bs.drop 8) hj', List.getElem_drop]
      congr 2
      omega

/-- The number of payload words. -/
theorem chunk8_length (bs : List UInt8) : (chunk8 bs).length = (bs.length + 7) / 8 := by
  induction h : bs.length using Nat.strongRecOn generalizing bs with
  | _ n ih =>
    by_cases hne : bs = []
    · subst hne; simp [chunk8_nil] at h ⊢; omega
    · rw [chunk8_ne_nil bs hne, List.length_cons,
        ih (bs.drop 8).length (by simp; have := List.length_pos_iff.mpr hne; omega) (bs.drop 8) rfl,
        List.length_drop]
      have := List.length_pos_iff.mpr hne
      omega

/-- The bytes of a string are the UTF-8 encodings of its characters, in order. -/
theorem utf8Bytes_eq (x : String) : utf8Bytes x = x.toList.flatMap String.utf8EncodeChar := by
  have hx : x.toByteArray = (String.ofList x.toList).toByteArray := by rw [String.ofList_toList]
  unfold utf8Bytes
  rw [hx, String.toByteArray_ofList, List.utf8Encode]

end ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F7.Slc

/-! ## The machine's backward decoder -/

/-- The UTF-8 bytes of a list of characters. -/
abbrev enc (l : List Char) : List UInt8 := l.flatMap String.utf8EncodeChar

/-- **The decoder of `str_lit_to_ctor`'s loop body**, on byte values `b j`, at the boundary `p` (bytes `[0, p)` not
yet consumed): the code point and the number of bytes it takes, or `none` (the text's jumps to `cl_exhausted`). The
text's tests in its order: `b < 0x80`; `b & 0xC0 = 0x80`; `p ≥ 2`; `b & 0xE0 = 0xC0`; `b & 0xC0 = 0x80`; `p ≥ 3`;
`b & 0xF0 = 0xE0`; `b & 0xC0 = 0x80`; `p ≥ 4`; `b & 0xF8 = 0xF0`, each mask test written as the bit field it reads
(`b & 0xC0 = 0x80` is `b / 64 % 4 = 2`), each OR of disjoint shifted fields as a sum. -/
def decBack (b : Nat → Nat) (p : Nat) : Option (Nat × Nat) :=
  if p = 0 then none else
  if b (p - 1) < 128 then some (b (p - 1), 1) else
  if b (p - 1) / 64 % 4 ≠ 2 then none else
  if p < 2 then none else
  if b (p - 2) / 32 % 8 = 6 then some ((b (p - 2) % 32) * 64 + b (p - 1) % 64, 2) else
  if b (p - 2) / 64 % 4 ≠ 2 then none else
  if p < 3 then none else
  if b (p - 3) / 16 % 16 = 14 then
    some ((b (p - 3) % 16) * 4096 + ((b (p - 2) % 64) * 64 + b (p - 1) % 64), 3) else
  if b (p - 3) / 64 % 4 ≠ 2 then none else
  if p < 4 then none else
  if b (p - 4) / 8 % 32 ≠ 30 then none else
  some ((b (p - 4) % 8) * 262144 + ((b (p - 3) % 64) * 4096 + ((b (p - 2) % 64) * 64 + b (p - 1) % 64)), 4)

theorem decBack_one {b : Nat → Nat} {p : Nat} (h0 : p ≠ 0) (h1 : b (p - 1) < 128) :
    decBack b p = some (b (p - 1), 1) := by
  unfold decBack; simp only [h0, h1, ↓reduceIte]

theorem decBack_two {b : Nat → Nat} {p : Nat} (h0 : 2 ≤ p) (h1 : ¬ b (p - 1) < 128)
    (h1c : b (p - 1) / 64 % 4 = 2) (h2 : b (p - 2) / 32 % 8 = 6) :
    decBack b p = some ((b (p - 2) % 32) * 64 + b (p - 1) % 64, 2) := by
  unfold decBack
  simp only [show p ≠ 0 by omega, h1, h1c, show ¬ p < 2 by omega, h2, ↓reduceIte, ne_eq, not_true_eq_false]

theorem decBack_three {b : Nat → Nat} {p : Nat} (h0 : 3 ≤ p) (h1 : ¬ b (p - 1) < 128)
    (h1c : b (p - 1) / 64 % 4 = 2) (h2 : ¬ b (p - 2) / 32 % 8 = 6) (h2c : b (p - 2) / 64 % 4 = 2)
    (h3 : b (p - 3) / 16 % 16 = 14) :
    decBack b p = some ((b (p - 3) % 16) * 4096 + ((b (p - 2) % 64) * 64 + b (p - 1) % 64), 3) := by
  unfold decBack
  simp only [show p ≠ 0 by omega, h1, h1c, show ¬ p < 2 by omega, h2, h2c, show ¬ p < 3 by omega, h3,
    ↓reduceIte, ne_eq, not_true_eq_false]

theorem decBack_four {b : Nat → Nat} {p : Nat} (h0 : 4 ≤ p) (h1 : ¬ b (p - 1) < 128)
    (h1c : b (p - 1) / 64 % 4 = 2) (h2 : ¬ b (p - 2) / 32 % 8 = 6) (h2c : b (p - 2) / 64 % 4 = 2)
    (h3 : ¬ b (p - 3) / 16 % 16 = 14) (h3c : b (p - 3) / 64 % 4 = 2) (h4 : b (p - 4) / 8 % 32 = 30) :
    decBack b p = some ((b (p - 4) % 8) * 262144 +
      ((b (p - 3) % 64) * 4096 + ((b (p - 2) % 64) * 64 + b (p - 1) % 64)), 4) := by
  unfold decBack
  simp only [show p ≠ 0 by omega, h1, h1c, show ¬ p < 2 by omega, h2, h2c, show ¬ p < 3 by omega, h3, h3c,
    show ¬ p < 4 by omega, h4, ↓reduceIte, ne_eq, not_true_eq_false]

/-! ## The decoder on a valid encoding -/

theorem enc_snoc (pre : List Char) (c : Char) : enc (pre ++ [c]) = enc pre ++ String.utf8EncodeChar c := by
  simp [enc, List.flatMap_append]

theorem length_enc_snoc (pre : List Char) (c : Char) :
    (enc (pre ++ [c])).length = (enc pre).length + c.utf8Size := by
  rw [enc_snoc, List.length_append, String.length_utf8EncodeChar]

/-- The code point's value is a valid scalar value. -/
theorem char_valid (c : Char) : c.toNat < 0xd800 ∨ (0xdfff < c.toNat ∧ c.toNat < 0x110000) := c.valid

theorem utf8Size_cases (c : Char) :
    (c.toNat ≤ 0x7f ∧ c.utf8Size = 1) ∨ (0x7f < c.toNat ∧ c.toNat ≤ 0x7ff ∧ c.utf8Size = 2) ∨
    (0x7ff < c.toNat ∧ c.toNat ≤ 0xffff ∧ c.utf8Size = 3) ∨ (0xffff < c.toNat ∧ c.utf8Size = 4) := by
  have hv : c.toNat = c.val.toNat := rfl
  unfold Char.utf8Size
  by_cases h1 : c.val ≤ UInt32.ofNatLT 0x7F (of_decide_eq_true rfl)
  · left; refine ⟨?_, by rw [if_pos h1]⟩
    rw [hv]; exact UInt32.le_iff_toNat_le.mp h1
  · by_cases h2 : c.val ≤ UInt32.ofNatLT 0x7FF (of_decide_eq_true rfl)
    · right; left
      have a := UInt32.le_iff_toNat_le.mp h2
      have b := mt UInt32.le_iff_toNat_le.mpr h1
      simp only [UInt32.toNat_ofNatLT] at a b
      refine ⟨by rw [hv]; omega, by rw [hv]; omega, by rw [if_neg h1, if_pos h2]⟩
    · by_cases h3 : c.val ≤ UInt32.ofNatLT 0xFFFF (of_decide_eq_true rfl)
      · right; right; left
        have a := UInt32.le_iff_toNat_le.mp h3
        have b := mt UInt32.le_iff_toNat_le.mpr h2
        simp only [UInt32.toNat_ofNatLT] at a b
        refine ⟨by rw [hv]; omega, by rw [hv]; omega, by rw [if_neg h1, if_neg h2, if_pos h3]⟩
      · right; right; right
        have b := mt UInt32.le_iff_toNat_le.mpr h3
        simp only [UInt32.toNat_ofNatLT] at b
        refine ⟨by rw [hv]; omega, by rw [if_neg h1, if_neg h2, if_neg h3]⟩

/-- **The decoder on a valid encoding**: at the end of the encoding of `pre ++ [c]`, the machine's decoder gives
the code point of `c` and its byte count. -/
theorem decBack_enc (pre : List Char) (c : Char) (b : Nat → Nat)
    (hb : ∀ j (hj : j < (enc (pre ++ [c])).length), b j = ((enc (pre ++ [c]))[j]'hj).toNat) :
    decBack b (enc (pre ++ [c])).length = some (c.toNat, c.utf8Size) := by
  have hP := length_enc_snoc pre c
  generalize hPdef : (enc pre).length = P at hP
  have hE : ∀ j (hj : j < (String.utf8EncodeChar c).length),
      b (P + j) = ((String.utf8EncodeChar c)[j]'hj).toNat := by
    intro j hj
    have hj' : P + j < (enc (pre ++ [c])).length := by
      rw [hP, ← String.length_utf8EncodeChar]; omega
    rw [hb (P + j) hj']
    congr 1
    simp only [enc_snoc]
    rw [List.getElem_append_right (by rw [hPdef]; omega)]
    congr 1; omega
  have hv := char_valid c
  have hcv : c.toNat = c.val.toNat := rfl
  rcases utf8Size_cases c with ⟨h1, hs⟩ | ⟨h1, h2, hs⟩ | ⟨h1, h2, hs⟩ | ⟨h1, hs⟩
  · have e0 := hE 0 (by rw [String.length_utf8EncodeChar, hs]; omega)
    simp only [String.utf8EncodeChar, ← hcv, show c.toNat ≤ 0x7f from h1, ↓reduceIte,
      List.getElem_cons_zero, UInt8.toNat_ofNat', Nat.add_zero] at e0
    rw [hP, hs, decBack_one (by omega) (by rw [show P + 1 - 1 = P by omega, e0]; omega)]
    rw [show P + 1 - 1 = P by omega, e0]; congr 2; omega
  · have e0 := hE 0 (by rw [String.length_utf8EncodeChar, hs]; omega)
    have e1 := hE 1 (by rw [String.length_utf8EncodeChar, hs]; omega)
    simp only [String.utf8EncodeChar, ← hcv, show ¬ c.toNat ≤ 0x7f by omega, show c.toNat ≤ 0x7ff from h2,
      ↓reduceIte, List.getElem_cons_zero, List.getElem_cons_succ, UInt8.toNat_ofNat', Nat.add_zero] at e0 e1
    rw [hP, hs]
    rw [decBack_two (by omega) (by rw [show P + 2 - 1 = P + 1 by omega, e1]; omega)
      (by rw [show P + 2 - 1 = P + 1 by omega, e1]; omega) (by rw [show P + 2 - 2 = P by omega, e0]; omega)]
    rw [show P + 2 - 1 = P + 1 by omega, show P + 2 - 2 = P by omega, e0, e1]
    congr 2; omega
  · have e0 := hE 0 (by rw [String.length_utf8EncodeChar, hs]; omega)
    have e1 := hE 1 (by rw [String.length_utf8EncodeChar, hs]; omega)
    have e2 := hE 2 (by rw [String.length_utf8EncodeChar, hs]; omega)
    simp only [String.utf8EncodeChar, ← hcv, show ¬ c.toNat ≤ 0x7f by omega, show ¬ c.toNat ≤ 0x7ff by omega,
      show c.toNat ≤ 0xffff from h2, ↓reduceIte, List.getElem_cons_zero, List.getElem_cons_succ,
      UInt8.toNat_ofNat', Nat.add_zero] at e0 e1 e2
    rw [hP, hs]
    rw [decBack_three (by omega) (by rw [show P + 3 - 1 = P + 2 by omega, e2]; omega)
      (by rw [show P + 3 - 1 = P + 2 by omega, e2]; omega) (by rw [show P + 3 - 2 = P + 1 by omega, e1]; omega)
      (by rw [show P + 3 - 2 = P + 1 by omega, e1]; omega) (by rw [show P + 3 - 3 = P by omega, e0]; omega)]
    rw [show P + 3 - 1 = P + 2 by omega, show P + 3 - 2 = P + 1 by omega, show P + 3 - 3 = P by omega,
      e0, e1, e2]
    congr 2; omega
  · have e0 := hE 0 (by rw [String.length_utf8EncodeChar, hs]; omega)
    have e1 := hE 1 (by rw [String.length_utf8EncodeChar, hs]; omega)
    have e2 := hE 2 (by rw [String.length_utf8EncodeChar, hs]; omega)
    have e3 := hE 3 (by rw [String.length_utf8EncodeChar, hs]; omega)
    simp only [String.utf8EncodeChar, ← hcv, show ¬ c.toNat ≤ 0x7f by omega, show ¬ c.toNat ≤ 0x7ff by omega,
      show ¬ c.toNat ≤ 0xffff by omega, ↓reduceIte, List.getElem_cons_zero, List.getElem_cons_succ,
      UInt8.toNat_ofNat', Nat.add_zero] at e0 e1 e2 e3
    rw [hP, hs]
    rw [decBack_four (by omega) (by rw [show P + 4 - 1 = P + 3 by omega, e3]; omega)
      (by rw [show P + 4 - 1 = P + 3 by omega, e3]; omega) (by rw [show P + 4 - 2 = P + 2 by omega, e2]; omega)
      (by rw [show P + 4 - 2 = P + 2 by omega, e2]; omega) (by rw [show P + 4 - 3 = P + 1 by omega, e1]; omega)
      (by rw [show P + 4 - 3 = P + 1 by omega, e1]; omega) (by rw [show P + 4 - 4 = P by omega, e0]; omega)]
    rw [show P + 4 - 1 = P + 3 by omega, show P + 4 - 2 = P + 2 by omega, show P + 4 - 3 = P + 1 by omega,
      show P + 4 - 4 = P by omega, e0, e1, e2, e3]
    congr 2; omega

end ConLecheX86.Prove.F7.Slc
