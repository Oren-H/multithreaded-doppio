import X86WP.Heap.Window
import ConLeche.Json.Text
import ConLecheX86.Prove.F1.PiBool

open Kraken.X64

open X86WP.Heap

namespace ConLecheX86.Prove.F1.Key

/-! ## Bytes -/

theorem wob8_eq (a : BitVec 8) : wordOfBytes .W8 [a] = a :=
  BitVec.eq_of_toNat_eq (ConLecheX86.Prove.F1.wob8_toNat a)

/-- The 1-byte load at `j` of a byte list is its byte `j`. -/
theorem load8 (L : List (BitVec 8)) (j : Nat) (hj : j < L.length) :
    wordOfBytes .W8 ((L.drop j).take 1) = L.getD j 0#8 := by
  rw [List.drop_eq_getElem_cons hj]
  simp only [List.take_succ_cons, List.take_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    Option.getD_some]
  exact wob8_eq _

theorem take_one_drop (L : List (BitVec 8)) (j : Nat) (hj : j < L.length) :
    (L.drop j).take 1 = [L.getD j 0#8] := by
  rw [List.drop_eq_getElem_cons hj]
  simp only [List.take_succ_cons, List.take_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    Option.getD_some]

theorem take_succ_drop (L : List (BitVec 8)) (j n : Nat) (hj : j < L.length) :
    (L.drop j).take (n + 1) = L.getD j 0#8 :: (L.drop (j + 1)).take n := by
  rw [List.drop_eq_getElem_cons hj]
  simp only [List.take_succ_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

theorem take_six_drop (L : List (BitVec 8)) (j : Nat) (hj : j + 6 ≤ L.length) :
    (L.drop j).take 6 = [L.getD j 0#8, L.getD (j + 1) 0#8, L.getD (j + 2) 0#8, L.getD (j + 3) 0#8,
      L.getD (j + 4) 0#8, L.getD (j + 5) 0#8] := by
  rw [take_succ_drop L j 5 (by omega), take_succ_drop L (j + 1) 4 (by omega),
    take_succ_drop L (j + 1 + 1) 3 (by omega), take_succ_drop L (j + 1 + 1 + 1) 2 (by omega),
    take_succ_drop L (j + 1 + 1 + 1 + 1) 1 (by omega), take_succ_drop L (j + 1 + 1 + 1 + 1 + 1) 0 (by omega)]
  simp only [List.take_zero]

theorem sw64_sw32 (b : BitVec 8) : BitVec.setWidth 64 (BitVec.setWidth 32 b) = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  have := b.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] <;> omega

theorem sw32_ofNat64 (v : Nat) (_hv : v < 2 ^ 32) : BitVec.setWidth 32 (BitVec.ofNat 64 v) = BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem u8_eq (b : BitVec 8) : UInt8.ofBitVec b = UInt8.ofNat b.toNat := by
  apply UInt8.toBitVec_inj.mp
  simp

theorem or_disjoint {a b k : Nat} (hb : b < 2 ^ k) (ha : 2 ^ k ∣ a) : a ||| b = a + b := by
  obtain ⟨q, rfl⟩ := ha
  exact (Nat.two_pow_add_eq_or_of_lt hb q).symm

/-! ## Finite facts over the byte values -/

/-- A byte value that is an ASCII letter. -/
def IsLetterN (v : Nat) : Prop := (65 ≤ v ∧ v ≤ 90) ∨ (97 ≤ v ∧ v ≤ 122)

instance (v : Nat) : Decidable (IsLetterN v) := by unfold IsLetterN; exact inferInstance

/-- The letter test of `pi_key__char` (`orl $32; subl $97; cmpl $25; ja`). -/
theorem letter_test_all : ∀ v, v < 256 →
    (((25#32).ult ((BitVec.ofNat 32 v ||| 32#32) - 97#32) = false) ↔ IsLetterN v) := by
  decide +kernel

theorem letter_test (v : Nat) (hv : v < 256) :
    (25#32).ult ((BitVec.ofNat 32 v ||| 32#32) - 97#32) = false ↔ IsLetterN v := letter_test_all v hv

/-- A letter byte is an unescaped character of a JSON string, the character with its value. -/
theorem letter_facts_all : ∀ v, v < 256 → IsLetterN v →
    (Char.ofNat v).toNat = v ∧ String.utf8EncodeChar (Char.ofNat v) = [UInt8.ofNat v] ∧
    0x20 ≤ (Char.ofNat v).val ∧ Char.ofNat v ≠ '"' ∧ Char.ofNat v ≠ '\\' := by
  decide +kernel

/-- A character code below 128 is a character with that code. -/
theorem ascii_toNat_all : ∀ v, v < 128 → (Char.ofNat v).toNat = v := by decide +kernel

theorem sw32_eq_ofNat (b : BitVec 8) : BitVec.setWidth 32 b = BitVec.ofNat 32 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  have := b.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] <;> omega

/-- A key character: an ASCII letter. -/
def IsLetter (c : Char) : Prop := (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122)

/-! ## The byte tests of the code, over the 256 byte values -/

theorem byte_all {P : BitVec 8 → Prop} (h : ∀ n, n < 256 → P (BitVec.ofNat 8 n)) (b : BitVec 8) : P b := by
  have := h b.toNat b.isLt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

theorem q34_all : ∀ n, n < 256 → (BitVec.setWidth 32 (BitVec.ofNat 8 n) == 34#32) = decide ((BitVec.ofNat 8 n).toNat = 34) := by
  decide +kernel

theorem q34 (b : BitVec 8) : (BitVec.setWidth 32 b == 34#32) = decide (b.toNat = 34) :=
  byte_all (P := fun b => (BitVec.setWidth 32 b == 34#32) = decide (b.toNat = 34)) q34_all b

theorem e_sw32 (b : BitVec 8) {c : Nat} (hc : c < 256) (h : BitVec.setWidth 32 b = BitVec.ofNat 32 c) :
    b.toNat = c := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  have := b.isLt; omega

/-- The high digit of `\u00XY`. -/
theorem hex_hi (b : BitVec 8) (h : (7#32).ult (BitVec.setWidth 32 b - 48#32) = false) :
    BitVec.setWidth 32 b - 48#32 = BitVec.ofNat 32 (b.toNat - 48) ∧
    ConLeche.Json.hexValue? (UInt8.ofBitVec b) = some (b.toNat - 48) ∧ b.toNat - 48 < 8 ∧ b.toNat ≠ 10 := by
  revert h
  refine byte_all (P := fun b => (7#32).ult (BitVec.setWidth 32 b - 48#32) = false →
    BitVec.setWidth 32 b - 48#32 = BitVec.ofNat 32 (b.toNat - 48) ∧
    ConLeche.Json.hexValue? (UInt8.ofBitVec b) = some (b.toNat - 48) ∧ b.toNat - 48 < 8 ∧ b.toNat ≠ 10) ?_ b
  decide +kernel

/-- The low digit, a decimal digit. -/
theorem hex_lo_digit (b : BitVec 8) (h : (9#32).ult (BitVec.setWidth 32 b - 48#32) = false) :
    BitVec.setWidth 32 b - 48#32 = BitVec.ofNat 32 (b.toNat - 48) ∧
    ConLeche.Json.hexValue? (UInt8.ofBitVec b) = some (b.toNat - 48) ∧ b.toNat - 48 < 16 ∧ b.toNat ≠ 10 := by
  revert h
  refine byte_all (P := fun b => (9#32).ult (BitVec.setWidth 32 b - 48#32) = false →
    BitVec.setWidth 32 b - 48#32 = BitVec.ofNat 32 (b.toNat - 48) ∧
    ConLeche.Json.hexValue? (UInt8.ofBitVec b) = some (b.toNat - 48) ∧ b.toNat - 48 < 16 ∧ b.toNat ≠ 10) ?_ b
  decide +kernel

/-- The low digit, a hex letter of either case (`leal 10(%r10), %r11d`). -/
theorem hex_lo_letter (b : BitVec 8) (h : (5#32).ult ((BitVec.setWidth 32 b ||| 32#32) - 97#32) = false) :
    BitVec.setWidth 32 (BitVec.setWidth 64 ((BitVec.setWidth 32 b ||| 32#32) - 97#32) + 10#64) =
      BitVec.ofNat 32 ((b.toNat ||| 32) - 87) ∧
    ConLeche.Json.hexValue? (UInt8.ofBitVec b) = some ((b.toNat ||| 32) - 87) ∧ (b.toNat ||| 32) - 87 < 16 ∧
    b.toNat ≠ 10 := by
  revert h
  refine byte_all (P := fun b => (5#32).ult ((BitVec.setWidth 32 b ||| 32#32) - 97#32) = false →
    BitVec.setWidth 32 (BitVec.setWidth 64 ((BitVec.setWidth 32 b ||| 32#32) - 97#32) + 10#64) =
      BitVec.ofNat 32 ((b.toNat ||| 32) - 87) ∧
    ConLeche.Json.hexValue? (UInt8.ofBitVec b) = some ((b.toNat ||| 32) - 87) ∧ (b.toNat ||| 32) - 87 < 16 ∧
    b.toNat ≠ 10) ?_ b
  decide +kernel

/-- The decoded-count test `cmpl $15, %ecx`. -/
theorem ult15_all : ∀ n, n < 16 → (BitVec.setWidth 32 (BitVec.ofNat 64 n)).ult 15#32 = decide (n < 15) := by
  decide +kernel

theorem sw32_ult (a b : BitVec 64) :
    (BitVec.setWidth 32 a).ult (BitVec.setWidth 32 b) = decide (a.toNat % 2 ^ 32 < b.toNat % 2 ^ 32) := by
  simp only [BitVec.ult, BitVec.toNat_setWidth]

theorem inc32 (n : Nat) (hn : n < 2 ^ 31) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n) + 1#32) = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem inc32' (a : BitVec 64) (hn : a.toNat < 2 ^ 31) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 a + 1#32)).toNat = a.toNat + 1 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem sw64_sw32' (a : BitVec 64) (h : a.toNat < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 a) = BitVec.ofNat 64 a.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The decoded value of a `\u00XY` escape: `shll $4, hi; orl lo, hi`. -/
theorem hex_join (a b : Nat) (ha : a < 8) (hb : b < 16) :
    (BitVec.ofNat 32 a <<< 4 ||| BitVec.ofNat 32 b).toNat = a * 16 + b := by
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have e1 : a % 2 ^ 32 * 2 ^ 4 % 2 ^ 32 = a * 16 := by
    rw [Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega)]; omega
  have e2 : b % 2 ^ 32 = b := Nat.mod_eq_of_lt (by omega)
  rw [e1, e2, or_disjoint (k := 4) (by omega) ⟨a, by omega⟩]

/-- `r9` after `shll $4, %r9d; orl %r11d, %r9d`. -/
theorem hex_r9 (a d : Nat) (ha : a < 8) (hd : d < 16) :
    BitVec.setWidth 64 (BitVec.ofNat 32 a <<< 4 ||| BitVec.ofNat 32 d) = BitVec.ofNat 64 (a * 16 + d) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, hex_join a d ha hd, BitVec.toNat_ofNat]

theorem letter_char (b : BitVec 8) (h : IsLetterN b.toNat) :
    0x0A#8 ∉ [b] ∧ ConLeche.Json.StrChar (bytesU [b]) (Char.ofNat b.toNat) := by
  obtain ⟨_, hE, h20, hq, hbs⟩ := letter_facts_all b.toNat b.isLt h
  refine ⟨?_, ?_⟩
  · intro hm
    simp only [List.mem_singleton] at hm
    have := congrArg BitVec.toNat hm
    simp only [BitVec.toNat_ofNat] at this
    unfold IsLetterN at h; omega
  · have hb : bytesU [b] = String.utf8EncodeChar (Char.ofNat b.toNat) := by
      rw [hE]; simp only [bytesU, List.map_cons, List.map_nil, u8_eq]
    rw [hb]
    exact ConLeche.Json.StrChar.unescaped h20 hq hbs

theorem esc_char (b0 b1 b2 b3 b4 b5 : BitVec 8) (h0 : b0.toNat = 92) (h1 : b1 = 117#8) (h2 : b2 = 48#8)
    (h3 : b3 = 48#8) (a d : Nat) (ha : a < 8) (hd : d < 16)
    (va : ConLeche.Json.hexValue? (UInt8.ofBitVec b4) = some a)
    (vd : ConLeche.Json.hexValue? (UInt8.ofBitVec b5) = some d) (n4 : b4.toNat ≠ 10) (n5 : b5.toNat ≠ 10) :
    0x0A#8 ∉ [b0, b1, b2, b3, b4, b5] ∧
      ConLeche.Json.StrChar (bytesU [b0, b1, b2, b3, b4, b5]) (Char.ofNat (a * 16 + d)) := by
  have e0 : b0 = 92#8 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
  subst e0 h1 h2 h3
  refine ⟨?_, ?_⟩
  · intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h <;>
      (have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega)
  · have hc : (Char.ofNat (a * 16 + d)).val.toNat = ((0 * 16 + 0) * 16 + a) * 16 + d := by
      have := ascii_toNat_all (a * 16 + d) (by omega)
      simp only [Char.toNat] at this; omega
    have hx : ConLeche.Json.Hex4 [0x30, 0x30, UInt8.ofBitVec b4, UInt8.ofBitVec b5]
        (Char.ofNat (a * 16 + d)).val.toNat := by
      rw [hc]; exact ConLeche.Json.Hex4.mk (by decide) (by decide) va vd
    have hb : bytesU [92#8, 117#8, 48#8, 48#8, b4, b5] =
        0x5C :: 0x75 :: [0x30, 0x30, UInt8.ofBitVec b4, UInt8.ofBitVec b5] := by
      simp only [bytesU, List.map_cons, List.map_nil]; rfl
    rw [hb]
    exact ConLeche.Json.StrChar.unicode hx

/-! ## The packing (two 64-bit registers as one 128-bit number) -/

def packNat (cs : List Char) : Nat := cs.foldl (fun a c => a * 256 + c.toNat) 0

/-- PACK: the length in bits 120..127, the bytes below it. -/
def PACK (cs : List Char) : Nat := cs.length * 2 ^ 120 + packNat cs

theorem packNat_snoc (cs : List Char) (c : Char) : packNat (cs ++ [c]) = packNat cs * 256 + c.toNat := by
  simp [packNat, List.foldl_append]

theorem foldl_pack_lt (cs : List Char) (h : ∀ c ∈ cs, c.toNat < 256) (a : Nat) :
    cs.foldl (fun a c => a * 256 + c.toNat) a < (a + 1) * 256 ^ cs.length := by
  induction cs generalizing a with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hc := h c (List.mem_cons_self ..)
    have := ih (fun d hd => h d (List.mem_cons_of_mem _ hd)) (a * 256 + c.toNat)
    calc _ < (a * 256 + c.toNat + 1) * 256 ^ cs.length := this
      _ ≤ (a + 1) * 256 * 256 ^ cs.length := Nat.mul_le_mul_right _ (by omega)
      _ = (a + 1) * 256 ^ (cs.length + 1) := by rw [Nat.pow_succ]; ac_rfl

theorem packNat_lt (cs : List Char) (h : ∀ c ∈ cs, c.toNat < 256) : packNat cs < 256 ^ cs.length := by
  have := foldl_pack_lt cs h 0
  simpa [packNat] using this

/-- One step of the packing: `shlq $8, hi; hi |= lo >> 56; shlq $8, lo; lo |= v`. -/
theorem pack_step (hi lo : BitVec 64) (v : Nat) (hv : v < 256) (hhi : hi.toNat < 2 ^ 56) :
    (hi <<< 8 ||| lo >>> 56).toNat * 2 ^ 64 + (lo <<< 8 ||| BitVec.ofNat 64 v).toNat =
      (hi.toNat * 2 ^ 64 + lo.toNat) * 256 + v := by
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hlo := lo.isLt
  have e1 : hi.toNat * 2 ^ 8 % 2 ^ 64 = hi.toNat * 2 ^ 8 := Nat.mod_eq_of_lt (by omega)
  have hq : lo.toNat / 2 ^ 56 < 2 ^ 8 := by omega
  rw [e1, or_disjoint hq ⟨hi.toNat, by rw [Nat.mul_comm]⟩]
  have hv' : v % 2 ^ 64 = v := Nat.mod_eq_of_lt (by omega)
  rw [hv']
  have hv8 : v < 2 ^ 8 := by omega
  have hd : 2 ^ 8 ∣ lo.toNat * 2 ^ 8 % 2 ^ 64 := by
    rw [Nat.dvd_mod_iff (by decide)]; exact Nat.dvd_mul_left _ _
  rw [or_disjoint hv8 hd]
  omega

/-- The end of the decode loop: `hi |= n << 56`. -/
theorem hi_lt {hi lo : BitVec 64} {cs : List Char} (hpk : hi.toNat * 2 ^ 64 + lo.toNat = packNat cs)
    (hcs : cs.length ≤ 15) (hlet : ∀ c ∈ cs, IsLetter c) : hi.toNat < 2 ^ 56 := by
  have h1 := packNat_lt cs (fun c hc => by have := hlet c hc; unfold IsLetter at this; omega)
  have h2 : 256 ^ cs.length ≤ 256 ^ 15 := Nat.pow_le_pow_right (by decide) hcs
  have h3 : (256 : Nat) ^ 15 = 2 ^ 120 := by rfl
  omega

theorem pack_end (hi n : BitVec 64) (hhi : hi.toNat < 2 ^ 56) (hn : n.toNat < 256) :
    (hi ||| n <<< 56).toNat = n.toNat * 2 ^ 56 + hi.toNat := by
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have e1 : n.toNat * 2 ^ 56 % 2 ^ 64 = n.toNat * 2 ^ 56 := Nat.mod_eq_of_lt (by omega)
  rw [e1, Nat.or_comm, or_disjoint hhi ⟨n.toNat, by rw [Nat.mul_comm]⟩]

/-! ## The JSON string -/

theorem strChars_snoc {s t : List UInt8} {cs : List Char} {c : Char}
    (h : ConLeche.Json.StrChars s cs) (hc : ConLeche.Json.StrChar t c) :
    ConLeche.Json.StrChars (s ++ t) (cs ++ [c]) := by
  induction h with
  | nil => simpa using ConLeche.Json.StrChars.cons hc ConLeche.Json.StrChars.nil
  | cons h1 _ ih =>
    rw [List.append_assoc]
    exact ConLeche.Json.StrChars.cons h1 ih

/-- The body of the key after one more raw character `[i, j)`. -/
theorem body_snoc (L : List (BitVec 8)) {i j : Nat} (hi : 1 ≤ i) (hij : i ≤ j) :
    (L.drop 1).take (j - 1) = (L.drop 1).take (i - 1) ++ (L.drop i).take (j - i) := by
  have e : j - 1 = (i - 1) + (j - i) := by omega
  rw [e, List.take_add, List.drop_drop]
  congr 3; omega

theorem take_snoc (L : List (BitVec 8)) {i j : Nat} (hij : i ≤ j) :
    L.take j = L.take i ++ (L.drop i).take (j - i) := by
  have e : j = i + (j - i) := by omega
  conv => lhs; rw [e]
  rw [List.take_add]

theorem bytesU_append (a b : List (BitVec 8)) : bytesU (a ++ b) = bytesU a ++ bytesU b := List.map_append ..

theorem nolf_app (L : List (BitVec 8)) {i j : Nat} (hij : i ≤ j) (h1 : 0x0A#8 ∉ L.take i)
    (h2 : 0x0A#8 ∉ (L.drop i).take (j - i)) : 0x0A#8 ∉ L.take j := by
  rw [take_snoc L hij, List.mem_append]
  rintro (h | h)
  · exact h1 h
  · exact h2 h

/-- The key's bytes: the opening quote, the raw text of `cs`, the closing quote. -/
theorem key_text (L : List (BitVec 8)) (i : Nat) (cs : List Char) (hi1 : 1 ≤ i) (hiL : i < L.length)
    (hq : L.take 1 = [0x22#8]) (hb : (L.getD i 0#8).toNat = 34)
    (hsc : ConLeche.Json.StrChars (bytesU ((L.drop 1).take (i - 1))) cs) :
    ConLeche.Json.StringText (bytesU (L.take (i + 1))) (String.ofList cs) := by
  have e1 : L.take (i + 1) = L.take i ++ (L.drop i).take 1 := by
    have := take_snoc L (show i ≤ i + 1 by omega)
    rwa [show i + 1 - i = 1 by omega] at this
  have e2 : L.take i = L.take 1 ++ (L.drop 1).take (i - 1) := take_snoc L hi1
  have hb' : L.getD i 0#8 = 0x22#8 := BitVec.eq_of_toNat_eq (by rw [hb]; rfl)
  rw [e1, e2, hq, take_one_drop _ _ hiL, hb', bytesU_append, bytesU_append]
  have h22 : bytesU [0x22#8] = [0x22] := rfl
  rw [h22, List.singleton_append]
  exact ConLeche.Json.StringText.mk hsc

theorem nolf_quote (L : List (BitVec 8)) (i : Nat) (hiL : i < L.length) (hnolf : 0x0A#8 ∉ L.take i)
    (hb : (L.getD i 0#8).toNat = 34) : 0x0A#8 ∉ L.take (i + 1) := by
  refine nolf_app L (show i ≤ i + 1 by omega) hnolf ?_
  rw [show i + 1 - i = 1 by omega, take_one_drop _ _ hiL]
  intro h
  simp only [List.mem_singleton] at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

/-- A row's packed spelling equals the two registers only if both words do. -/
theorem row_split {lo hi a b : BitVec 64} (h : a.toNat + 2 ^ 64 * b.toNat = hi.toNat * 2 ^ 64 + lo.toNat) :
    a = lo ∧ b = hi := by
  have ha := a.isLt; have hl := lo.isLt
  constructor
  · apply BitVec.eq_of_toNat_eq; omega
  · apply BitVec.eq_of_toNat_eq; omega

end ConLecheX86.Prove.F1.Key
