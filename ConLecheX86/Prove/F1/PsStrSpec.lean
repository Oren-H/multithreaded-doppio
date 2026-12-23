import ConLecheX86.Prove.F1.Line
import ConLeche.Verify.Scan.Proof.JsonParseCorrect

open Kraken.X64

open ConLecheX86.Prove.F1 ConLeche.Json

namespace ConLecheX86.Prove.F1.PsStr

/-! ## The table `ps_str__cls` of the text: 256 class bytes, then 256 hexadecimal digit values -/

/-- Bytes 0..127 of `ps_str__cls`. -/
def clsSeg0 : List (BitVec 8) :=
  [3#8, 3#8, 3#8, 3#8, 3#8, 3#8, 3#8, 3#8, 3#8, 3#8, 3#8, 3#8, 3#8, 3#8, 3#8, 3#8,
   3#8, 3#8, 3#8, 3#8, 3#8, 3#8, 3#8, 3#8, 3#8, 3#8, 3#8, 3#8, 3#8, 3#8, 3#8, 3#8,
   0#8, 0#8, 1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
   0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
   0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
   0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 2#8, 0#8, 0#8, 0#8,
   0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
   0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]

/-- Bytes 128..255 of `ps_str__cls`. -/
def clsSeg1 : List (BitVec 8) :=
  [4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8,
   4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8,
   4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8,
   4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8,
   4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8,
   4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8,
   4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8,
   4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8, 4#8]

/-- Bytes 256..383 of `ps_str__cls`. -/
def clsSeg2 : List (BitVec 8) :=
  [255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8,
   255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8,
   255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8,
   0#8, 1#8, 2#8, 3#8, 4#8, 5#8, 6#8, 7#8, 8#8, 9#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8,
   255#8, 10#8, 11#8, 12#8, 13#8, 14#8, 15#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8,
   255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8,
   255#8, 10#8, 11#8, 12#8, 13#8, 14#8, 15#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8,
   255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8]

/-- Bytes 384..511 of `ps_str__cls`. -/
def clsSeg3 : List (BitVec 8) :=
  [255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8,
   255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8,
   255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8,
   255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8,
   255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8,
   255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8,
   255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8,
   255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8, 255#8]

/-- The 512 bytes of `ps_str__cls`, in the order of the text's `.byte` lines. -/
def clsBytes : List (BitVec 8) := (clsSeg0 ++ clsSeg1) ++ (clsSeg2 ++ clsSeg3)

/-- A byte's class in `ps_str__cls`: 0 plain (`0x20..0x7F` but `"` and `\`), 1 `"`, 2 `\`, 3 below `0x20`,
4 from `0x80` on. -/
def clsOfN (b : Nat) : Nat :=
  if b < 0x20 then 3 else if b = 0x22 then 1 else if b = 0x5C then 2 else if b < 0x80 then 0 else 4

/-- A byte's hexadecimal digit value in `ps_str__cls` (bytes 256..511), 255 for a byte that is no digit. -/
def hexOfN (b : Nat) : Nat := (hexValue? (UInt8.ofNat b)).getD 255

theorem clsBytes_length : clsBytes.length = 512 := by decide +kernel

theorem cls_at_all : ∀ b : Fin 256, (clsBytes.drop b.val).take 1 = [BitVec.ofNat 8 (clsOfN b.val)] := by
  decide +kernel

theorem hex_at_all : ∀ b : Fin 256,
    (clsBytes.drop (256 + b.val)).take 1 = [BitVec.ofNat 8 (hexOfN b.val)] := by
  decide +kernel

theorem cls_at {b : Nat} (hb : b < 256) : (clsBytes.drop b).take 1 = [BitVec.ofNat 8 (clsOfN b)] :=
  cls_at_all ⟨b, hb⟩

theorem hex_at {b : Nat} (hb : b < 256) :
    (clsBytes.drop (256 + b)).take 1 = [BitVec.ofNat 8 (hexOfN b)] :=
  hex_at_all ⟨b, hb⟩

theorem clsOfN_lt (b : Nat) : clsOfN b < 5 := by
  unfold clsOfN; repeat' split
  all_goals omega

theorem cls0 {b : Nat} (h : clsOfN b = 0) : 0x20 ≤ b ∧ b < 0x80 ∧ b ≠ 0x22 ∧ b ≠ 0x5C := by
  unfold clsOfN at h; repeat' split at h
  all_goals omega

theorem cls1 {b : Nat} (h : clsOfN b = 1) : b = 0x22 := by
  unfold clsOfN at h; repeat' split at h
  all_goals omega

theorem cls2 {b : Nat} (h : clsOfN b = 2) : b = 0x5C := by
  unfold clsOfN at h; repeat' split at h
  all_goals omega

theorem cls4 {b : Nat} (h : clsOfN b = 4) : 0x80 ≤ b := by
  unfold clsOfN at h; repeat' split at h
  all_goals omega

theorem hexOfN_le (b : Nat) : hexOfN b ≤ 255 := by
  unfold hexOfN
  cases hv : hexValue? (UInt8.ofNat b) with
  | none => simp
  | some v => have := hexValue?_lt hv; simp; omega

/-- A table value at most 15 is the byte's hexadecimal digit value; such a byte is no LF. -/
theorem hex_ok {b : Nat} (h : hexOfN b ≤ 15) :
    hexValue? (UInt8.ofNat b) = some (hexOfN b) ∧ hexOfN b < 16 := by
  unfold hexOfN at *
  cases hv : hexValue? (UInt8.ofNat b) with
  | none => rw [hv] at h; simp at h
  | some v => rw [hv] at h; simp only [Option.getD_some] at h ⊢; exact ⟨trivial, by omega⟩

theorem hex_ne_lf {b : Nat} (h : hexOfN b ≤ 15) (hb : b < 256) : b ≠ 10 := by
  intro e; subst e
  have : hexOfN 10 = 255 := by decide
  omega

/-! ## Characters and their UTF-8 encodings -/

theorem valid_of {u : Nat} (h : u < 0xD800 ∨ (0xE000 ≤ u ∧ u < 0x110000)) : u.isValidChar := by
  simp only [Nat.isValidChar]; omega

theorem val_ofNat {u : Nat} (h : u.isValidChar) : (Char.ofNat u).val.toNat = u := charOfNat_toNat h

theorem plain_of {u : Nat} (hv : u.isValidChar) (h20 : 0x20 ≤ u) (hq : u ≠ 0x22) (hb : u ≠ 0x5C) :
    PlainChar (Char.ofNat u) := by
  have e := charOfNat_toNat hv
  refine ⟨?_, ?_, ?_⟩
  · have h : (0x20 : UInt32) ≤ (Char.ofNat u).val ↔ 0x20 ≤ (Char.ofNat u).toNat := by
      rw [UInt32.le_iff_toNat_le]; rfl
    rw [h, e]; exact h20
  · have h : Char.ofNat u ≠ '"' ↔ (Char.ofNat u).toNat ≠ 0x22 := by
      rw [ne_eq, ← Char.toNat_inj]; rfl
    rw [h, e]; exact hq
  · have h : Char.ofNat u ≠ '\\' ↔ (Char.ofNat u).toNat ≠ 0x5C := by
      rw [ne_eq, ← Char.toNat_inj]; rfl
    rw [h, e]; exact hb

theorem itT {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by
  simp [h]

theorem itF {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) : (if c then a else b) = b := by
  simp [h]

theorem l2 {a b c d : Nat} (h1 : a = c) (h2 : b = d) :
    [UInt8.ofNat a, UInt8.ofNat b] = [UInt8.ofNat c, UInt8.ofNat d] := by subst h1 h2; rfl

theorem l3 {a b c a' b' c' : Nat} (h1 : a = a') (h2 : b = b') (h3 : c = c') :
    [UInt8.ofNat a, UInt8.ofNat b, UInt8.ofNat c] = [UInt8.ofNat a', UInt8.ofNat b', UInt8.ofNat c'] := by
  subst h1 h2 h3; rfl

theorem l4 {a b c d a' b' c' d' : Nat} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    [UInt8.ofNat a, UInt8.ofNat b, UInt8.ofNat c, UInt8.ofNat d] =
      [UInt8.ofNat a', UInt8.ofNat b', UInt8.ofNat c', UInt8.ofNat d'] := by
  subst h1 h2 h3 h4; rfl

theorem enc1 {u : Nat} (h : u < 0x80) : String.utf8EncodeChar (Char.ofNat u) = [UInt8.ofNat u] := by
  have hv := val_ofNat (valid_of (u := u) (by omega))
  simp only [String.utf8EncodeChar, hv]
  rw [itT (by omega)]

theorem enc2 {u : Nat} (h1 : 0x80 ≤ u) (h2 : u < 0x800) :
    String.utf8EncodeChar (Char.ofNat u) = [UInt8.ofNat (u / 64 + 0xC0), UInt8.ofNat (u % 64 + 0x80)] := by
  have hv := val_ofNat (valid_of (u := u) (by omega))
  simp only [String.utf8EncodeChar, hv]
  rw [itF (by omega), itT (by omega)]
  exact l2 (by omega) (by omega)

theorem enc3 {u : Nat} (h1 : 0x800 ≤ u) (h2 : u < 0x10000) (hs : u < 0xD800 ∨ 0xE000 ≤ u) :
    String.utf8EncodeChar (Char.ofNat u) =
      [UInt8.ofNat (u / 4096 + 0xE0), UInt8.ofNat (u / 64 % 64 + 0x80), UInt8.ofNat (u % 64 + 0x80)] := by
  have hv := val_ofNat (valid_of (u := u) (by omega))
  simp only [String.utf8EncodeChar, hv]
  rw [itF (by omega), itF (by omega), itT (by omega)]
  exact l3 (by omega) (by omega) (by omega)

theorem enc4 {u : Nat} (h1 : 0x10000 ≤ u) (h2 : u < 0x110000) :
    String.utf8EncodeChar (Char.ofNat u) =
      [UInt8.ofNat (u / 262144 + 0xF0), UInt8.ofNat (u / 4096 % 64 + 0x80), UInt8.ofNat (u / 64 % 64 + 0x80),
        UInt8.ofNat (u % 64 + 0x80)] := by
  have hv := val_ofNat (valid_of (u := u) (by omega))
  simp only [String.utf8EncodeChar, hv]
  rw [itF (by omega), itF (by omega), itF (by omega)]
  exact l4 (by omega) (by omega) (by omega) (by omega)

/-! ## The UTF-8 sequences the code accepts are the encodings of characters from `0x80` on -/

theorem utf8_2 {b0 b1 : Nat} (h0 : 0xC2 ≤ b0) (h0' : b0 ≤ 0xDF) (h1 : 0x80 ≤ b1) (h1' : b1 ≤ 0xBF) :
    ∃ c, PlainChar c ∧ String.utf8EncodeChar c = [UInt8.ofNat b0, UInt8.ofNat b1] := by
  refine ⟨Char.ofNat ((b0 - 0xC0) * 64 + (b1 - 0x80)), plain_of (valid_of (by omega)) (by omega) (by omega)
    (by omega), ?_⟩
  rw [enc2 (by omega) (by omega)]
  exact l2 (by omega) (by omega)

theorem utf8_3 {b0 b1 b2 : Nat} (h0 : 0xE0 ≤ b0) (h0' : b0 ≤ 0xEF) (h1 : 0x80 ≤ b1) (h1' : b1 ≤ 0xBF)
    (he0 : b0 = 0xE0 → 0xA0 ≤ b1) (hed : b0 = 0xED → b1 ≤ 0x9F) (h2 : 0x80 ≤ b2) (h2' : b2 ≤ 0xBF) :
    ∃ c, PlainChar c ∧ String.utf8EncodeChar c = [UInt8.ofNat b0, UInt8.ofNat b1, UInt8.ofNat b2] := by
  have hs : (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) < 0xD800 ∨
      0xE000 ≤ (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) := by
    by_cases h : b0 = 0xED
    · have := hed h; omega
    · omega
  have hlo : 0x800 ≤ (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) := by
    by_cases h : b0 = 0xE0
    · have := he0 h; omega
    · omega
  refine ⟨Char.ofNat ((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)),
    plain_of (valid_of (by omega)) (by omega) (by omega) (by omega), ?_⟩
  rw [enc3 hlo (by omega) hs]
  exact l3 (by omega) (by omega) (by omega)

theorem utf8_4 {b0 b1 b2 b3 : Nat} (h0 : 0xF0 ≤ b0) (h0' : b0 ≤ 0xF4) (h1 : 0x80 ≤ b1) (h1' : b1 ≤ 0xBF)
    (hf0 : b0 = 0xF0 → 0x90 ≤ b1) (hf4 : b0 = 0xF4 → b1 ≤ 0x8F) (h2 : 0x80 ≤ b2) (h2' : b2 ≤ 0xBF)
    (h3 : 0x80 ≤ b3) (h3' : b3 ≤ 0xBF) :
    ∃ c, PlainChar c ∧
      String.utf8EncodeChar c = [UInt8.ofNat b0, UInt8.ofNat b1, UInt8.ofNat b2, UInt8.ofNat b3] := by
  have hlo : 0x10000 ≤ (b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80) := by
    by_cases h : b0 = 0xF0
    · have := hf0 h; omega
    · omega
  have hhi : (b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80) < 0x110000 := by
    by_cases h : b0 = 0xF4
    · have := hf4 h; omega
    · omega
  refine ⟨Char.ofNat ((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)),
    plain_of (valid_of (by omega)) (by omega) (by omega) (by omega), ?_⟩
  rw [enc4 hlo hhi]
  exact l4 (by omega) (by omega) (by omega) (by omega)

/-- A plain ASCII byte is the encoding of a plain character. -/
theorem ascii_plain {b : Nat} (h20 : 0x20 ≤ b) (h80 : b < 0x80) (hq : b ≠ 0x22) (hbs : b ≠ 0x5C) :
    ∃ c, PlainChar c ∧ String.utf8EncodeChar c = [UInt8.ofNat b] :=
  ⟨Char.ofNat b, plain_of (valid_of (by omega)) h20 hq hbs, enc1 h80⟩

/-! ## Escapes -/

/-- The short escapes of the code: the byte after the backslash and the byte written. -/
def ShortEsc (e w : Nat) : Prop :=
  (e = 34 ∧ w = 34) ∨ (e = 92 ∧ w = 92) ∨ (e = 47 ∧ w = 47) ∨ (e = 98 ∧ w = 8) ∨ (e = 102 ∧ w = 12) ∨
    (e = 110 ∧ w = 10) ∨ (e = 114 ∧ w = 13) ∨ (e = 116 ∧ w = 9)

theorem short_esc {e w : Nat} (h : ShortEsc e w) :
    ∃ c, StrChar [0x5C, UInt8.ofNat e] c ∧ String.utf8EncodeChar c = [UInt8.ofNat w] := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact ⟨_, .escaped .quote, by decide⟩
  · exact ⟨_, .escaped .backslash, by decide⟩
  · exact ⟨_, .escaped .slash, by decide⟩
  · exact ⟨_, .escaped .backspace, by decide⟩
  · exact ⟨_, .escaped .formfeed, by decide⟩
  · exact ⟨_, .escaped .linefeed, by decide⟩
  · exact ⟨_, .escaped .carriageReturn, by decide⟩
  · exact ⟨_, .escaped .tab, by decide⟩

theorem short_esc_ne_lf {e w : Nat} (h : ShortEsc e w) : e ≠ 10 := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide

/-- Four hexadecimal digits, as the code combines them. -/
def hex4N (va vb vc vd : Nat) : Nat := ((va * 16 + vb) * 16 + vc) * 16 + vd

theorem uni_bmp {a b c d : UInt8} {va vb vc vd : Nat} (ha : hexValue? a = some va) (hb : hexValue? b = some vb)
    (hc : hexValue? c = some vc) (hd : hexValue? d = some vd)
    (hs : hex4N va vb vc vd < 0xD800 ∨ 0xE000 ≤ hex4N va vb vc vd) :
    StrChar [0x5C, 0x75, a, b, c, d] (Char.ofNat (hex4N va vb vc vd)) := by
  have la := hexValue?_lt ha; have lb := hexValue?_lt hb; have lc := hexValue?_lt hc; have ld := hexValue?_lt hd
  have hv : (Char.ofNat (hex4N va vb vc vd)).val.toNat = hex4N va vb vc vd :=
    val_ofNat (valid_of (by unfold hex4N at *; omega))
  have hx : Hex4 [a, b, c, d] (Char.ofNat (hex4N va vb vc vd)).val.toNat := by
    rw [hv]; exact Hex4.mk ha hb hc hd
  exact .unicode hx

/-- The character of a surrogate pair, as the code computes it. -/
def pairN (hi lo : Nat) : Nat := 0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)

theorem uni_pair {a b c d e f g h : UInt8} {va vb vc vd ve vf vg vh : Nat} (ha : hexValue? a = some va)
    (hb : hexValue? b = some vb) (hc : hexValue? c = some vc) (hd : hexValue? d = some vd)
    (he : hexValue? e = some ve) (hf : hexValue? f = some vf) (hg : hexValue? g = some vg)
    (hh : hexValue? h = some vh)
    (a1 : 0xD800 ≤ hex4N va vb vc vd) (a2 : hex4N va vb vc vd < 0xDC00)
    (a3 : 0xDC00 ≤ hex4N ve vf vg vh) (a4 : hex4N ve vf vg vh < 0xE000) :
    StrChar [0x5C, 0x75, a, b, c, d, 0x5C, 0x75, e, f, g, h]
      (Char.ofNat (pairN (hex4N va vb vc vd) (hex4N ve vf vg vh))) := by
  have hv : (Char.ofNat (pairN (hex4N va vb vc vd) (hex4N ve vf vg vh))).val.toNat =
      0x10000 + (hex4N va vb vc vd - 0xD800) * 0x400 + (hex4N ve vf vg vh - 0xDC00) :=
    val_ofNat (valid_of (by unfold pairN; omega))
  exact .surrogatePair (Hex4.mk ha hb hc hd) (Hex4.mk he hf hg hh) a1 a2 a3 a4 hv

/-! ## The loop invariants -/

theorem bytesU_append' (a b : List (BitVec 8)) : bytesU (a ++ b) = bytesU a ++ bytesU b := List.map_append ..

/-- FAST mode: the `k` bytes read are the encodings of plain characters (no backslash, no quote, no control). -/
def FastOk (L : List (BitVec 8)) (k : Nat) : Prop :=
  ∃ cs : List Char, (∀ c ∈ cs, PlainChar c) ∧ cs.flatMap String.utf8EncodeChar = bytesU (L.take k)

/-- COPY mode: the `k` bytes read are con-leche's string contents of `cs`, whose encodings are the bytes `A`
written to STRBUF. -/
def CopyOk (L : List (BitVec 8)) (k : Nat) (A : List (BitVec 8)) : Prop :=
  ∃ cs : List Char, StrChars (bytesU (L.take k)) cs ∧ cs.flatMap String.utf8EncodeChar = bytesU A

theorem fastOk_zero (L : List (BitVec 8)) : FastOk L 0 := ⟨[], by simp, by simp [bytesU]⟩

theorem FastOk.step {L : List (BitVec 8)} {k n : Nat} {c : Char} (h : FastOk L k) (hc : PlainChar c)
    (he : bytesU ((L.drop k).take n) = String.utf8EncodeChar c) : FastOk L (k + n) := by
  obtain ⟨cs, hp, hb⟩ := h
  refine ⟨cs ++ [c], ?_, ?_⟩
  · intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · exact hp d hd
    · simp only [List.mem_singleton] at hd; subst hd; exact hc
  · rw [List.take_add, bytesU_append', ← hb, he, List.flatMap_append]; simp

theorem CopyOk.of_fast {L : List (BitVec 8)} {k : Nat} (h : FastOk L k) : CopyOk L k (L.take k) := by
  obtain ⟨cs, hp, hb⟩ := h
  exact ⟨cs, hb ▸ strChars_flatMap cs hp, hb⟩

theorem CopyOk.step {L : List (BitVec 8)} {k n : Nat} {A W : List (BitVec 8)} {c : Char} (h : CopyOk L k A)
    (hc : StrChar (bytesU ((L.drop k).take n)) c) (hw : bytesU W = String.utf8EncodeChar c) :
    CopyOk L (k + n) (A ++ W) := by
  obtain ⟨cs, hs, hb⟩ := h
  refine ⟨cs ++ [c], ?_, ?_⟩
  · rw [List.take_add, bytesU_append']
    exact strChars_append hs (by simpa using StrChars.cons hc StrChars.nil)
  · rw [bytesU_append', ← hb, hw, List.flatMap_append]; simp

theorem CopyOk.plain {L : List (BitVec 8)} {k n : Nat} {A W : List (BitVec 8)} {c : Char} (h : CopyOk L k A)
    (hc : PlainChar c) (he : bytesU ((L.drop k).take n) = String.utf8EncodeChar c) (hw : bytesU W = bytesU ((L.drop k).take n)) :
    CopyOk L (k + n) (A ++ W) :=
  h.step (he ▸ StrChar.unescaped hc.1 hc.2.1 hc.2.2) (hw.trans he)

/-! ## The end: the closing quote -/

theorem nolf_get {L : List (BitVec 8)} {q : Nat} (h : 0x0A#8 ∉ L.take q) (hq : q ≤ L.length) :
    ∀ j (hj : j < q), L[j]'(by omega) ≠ 0x0A#8 := by
  intro j hj he
  apply h
  rw [List.mem_iff_getElem]
  exact ⟨j, by rw [List.length_take]; omega, by rw [List.getElem_take]; exact he⟩

theorem line_quote {L : List (BitVec 8)} {q : Nat} (hq : q < L.length) (hnolf : 0x0A#8 ∉ L.take q)
    (hquote : L[q] = 0x22#8) :
    line L = bytesU (L.take q) ++ 0x22 :: line (L.drop (q + 1)) := by
  rw [line_drop (k := q) (by omega) (nolf_get hnolf (by omega)), line_of_ne hq (by rw [hquote]; decide), hquote]
  rfl

theorem str_end {L : List (BitVec 8)} {q : Nat} {cs : List Char} (hq : q < L.length)
    (hnolf : 0x0A#8 ∉ L.take q) (hquote : L[q] = 0x22#8) (hsc : StrChars (bytesU (L.take q)) cs) :
    parseStringRest (line L) = some (String.ofList cs, (line L).drop (q + 1)) := by
  have e := line_quote hq hnolf hquote
  have hlen : (bytesU (L.take q) ++ [0x22]).length = q + 1 := by
    simp only [List.length_append, bytesU_length, List.length_take, List.length_singleton]; omega
  rw [e, parseStringRest_complete hsc, ← List.singleton_append, ← List.append_assoc, List.drop_left' hlen]

theorem toList_loop (b : ByteArray) : ∀ (n i : Nat) (r : List UInt8), b.size - i = n →
    ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i
  | 0, i, r, h => by
    rw [ByteArray.toList.loop, itF (by omega)]
    rw [List.drop_eq_nil_of_le (by simp only [Array.length_toList]; exact Nat.le_of_lt_succ (by
      have : b.size = b.data.size := rfl; omega))]
    simp
  | n + 1, i, r, h => by
    rw [ByteArray.toList.loop, itT (by omega), toList_loop b n (i + 1) _ (by omega)]
    have hi : i < b.data.toList.length := by
      simp only [Array.length_toList]; have : b.size = b.data.size := rfl; omega
    rw [List.drop_eq_getElem_cons hi]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 2
    simp only [ByteArray.get!, Array.getElem_toList]
    exact getElem!_pos b.data i (by simpa using hi)

theorem toList_eq (b : ByteArray) : b.toList = b.data.toList := by
  rw [ByteArray.toList, toList_loop b _ 0 [] rfl]; simp

theorem ofList_toUTF8 (cs : List Char) :
    (String.ofList cs).toUTF8.toList = cs.flatMap String.utf8EncodeChar := by
  rw [toList_eq, String.toUTF8_eq_toByteArray, String.toByteArray_ofList, List.utf8Encode]

theorem ofList_size (cs : List Char) :
    (String.ofList cs).utf8ByteSize = (cs.flatMap String.utf8EncodeChar).length := by
  rw [← String.size_toByteArray, String.toByteArray_ofList, List.utf8Encode] <;> rfl

end ConLecheX86.Prove.F1.PsStr
