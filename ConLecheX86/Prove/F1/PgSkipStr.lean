import ConLecheX86.Prove.F1.PgMeta
import ConLecheX86.Prove.F1.PsStrSpec
import ConLecheX86.Prove.F1.KeyLemmas

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.F1
open ConLeche.Json (StrChar StrChars Hex4 hexValue? PlainChar)

namespace ConLecheX86.Prove.F1.PgMeta

/-! ## The value side -/

/-- The loop invariant at `pg_skip_str__next` with the cursor at `p + i`: no LF among the `i` bytes read, and they
are con-leche's string contents `StrChars` of some characters. -/
def InvSk (L : List (BitVec 8)) (i : Nat) : Prop :=
  0x0A#8 ∉ L.take i ∧ ∃ cs, StrChars (bytesU (L.take i)) cs

/-- The bytes at `a`, `a + 1` are `\u`. -/
def EscSk (L : List (BitVec 8)) (a : Nat) : Prop := L.getD a 0#8 = 92#8 ∧ L.getD (a + 1) 0#8 = 117#8

/-- The hexadecimal value of a list of bytes, if they all are hexadecimal digits. -/
def hexv_sk (bs : List UInt8) : Option Nat :=
  bs.foldl (fun acc b => acc.bind fun v => (hexValue? b).map fun d => v * 16 + d) (some 0)

/-- The `j` bytes at `a` are hexadecimal digits of value `v`. -/
def HexSk (L : List (BitVec 8)) (a j v : Nat) : Prop :=
  hexv_sk (bytesU ((L.drop a).take j)) = some v ∧ v < 16 ^ j

theorem hexv_snoc_sk (bs : List UInt8) (b : UInt8) :
    hexv_sk (bs ++ [b]) = (hexv_sk bs).bind fun v => (hexValue? b).map fun d => v * 16 + d := by
  simp only [hexv_sk, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem hex4_sk {h : List UInt8} {w : Nat} (hv : hexv_sk h = some w) (hl : h.length = 4) : Hex4 h w := by
  match h, hl with
  | [a, b, c, d], _ =>
    simp only [hexv_sk, List.foldl_cons, List.foldl_nil] at hv
    cases ha : hexValue? a <;> cases hb : hexValue? b <;> cases hc : hexValue? c <;> cases hd : hexValue? d <;>
      simp [ha, hb, hc, hd] at hv
    subst hv
    have := Hex4.mk ha hb hc hd
    simpa using this

theorem hexSk_zero (L : List (BitVec 8)) (a : Nat) : HexSk L a 0 0 :=
  ⟨by simp [hexv_sk, bytesU], by decide⟩

theorem take_snoc_sk (L : List (BitVec 8)) {a j : Nat} {b : BitVec 8} (hj : a + j < L.length)
    (hb : L.getD (a + j) 0#8 = b) : (L.drop a).take (j + 1) = (L.drop a).take j ++ [b] := by
  rw [List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem hj]
  simp only [Option.toList_some]
  congr 2
  rw [← hb, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

theorem hexSk_step {L : List (BitVec 8)} {a j v d : Nat} {b : BitVec 8} (h : HexSk L a j v)
    (hj : a + j < L.length) (hb : L.getD (a + j) 0#8 = b) (hx : hexValue? (UInt8.ofBitVec b) = some d) :
    HexSk L a (j + 1) (v * 16 + d) := by
  obtain ⟨h1, h2⟩ := h
  have hd := ConLeche.Json.hexValue?_lt hx
  refine ⟨?_, ?_⟩
  · rw [take_snoc_sk L hj hb, Key.bytesU_append, show bytesU [b] = [UInt8.ofBitVec b] from rfl, hexv_snoc_sk, h1]
    simp [hx]
  · rw [Nat.pow_succ]; omega

theorem hexSk_four {L : List (BitVec 8)} {a w : Nat} (h : HexSk L a 4 w) (ha : a + 4 ≤ L.length) :
    Hex4 (bytesU ((L.drop a).take 4)) w ∧ w < 0x10000 := by
  refine ⟨hex4_sk h.1 ?_, by have := h.2; omega⟩
  rw [bytesU_length, List.length_take, List.length_drop]; omega

/-- No LF among the bytes of a list whose bytes are all not 10. -/
theorem nolf_sk {l : List (BitVec 8)} (h : ∀ b ∈ l, b.toNat ≠ 10) : 0x0A#8 ∉ l := by
  intro hm
  have := h _ hm
  exact this rfl

theorem nolf1_sk {L : List (BitVec 8)} {p : Nat} {b : BitVec 8} (h : 0x0A#8 ∉ L.take p) (hp : p < L.length)
    (hb : L.getD p 0#8 = b) (h10 : b.toNat ≠ 10) : 0x0A#8 ∉ L.take (p + 1) := by
  have e := take_snoc_sk L (a := 0) (j := p) (b := b) (by omega) (by rw [Nat.zero_add]; exact hb)
  rw [List.drop_zero] at e
  rw [e]
  simp only [List.mem_append, List.mem_singleton, not_or]
  refine ⟨h, fun e => h10 (by rw [← e]; rfl)⟩

theorem lf_bound_sk {L : List (BitVec 8)} {i : Nat} (hinv : LineInv L) (hno : 0x0A#8 ∉ L.take i) :
    i + 8 ≤ L.length := by
  obtain ⟨⟨e, he, hlen⟩, _⟩ := hinv
  rcases Nat.lt_or_ge e i with h | h
  · exfalso; apply hno
    rw [List.mem_iff_getElem?]
    exact ⟨e, by rw [List.getElem?_take, ite_eq_left h, he]⟩
  · omega

theorem invSk_zero (L : List (BitVec 8)) : InvSk L 0 :=
  ⟨by simp, [], by simpa [bytesU] using StrChars.nil⟩

/-- One more element of the string: `n` bytes, no LF among them, one `StrChar`. -/
theorem invSk_step {L : List (BitVec 8)} {i n : Nat} {bs : List (BitVec 8)} (h : InvSk L i)
    (ht : (L.drop i).take n = bs) (hb : 0x0A#8 ∉ bs ∧ ∃ c, StrChar (bytesU bs) c) : InvSk L (i + n) := by
  obtain ⟨hno, cs, hcs⟩ := h
  obtain ⟨hnl, c, hc⟩ := hb
  refine ⟨?_, cs ++ [c], ?_⟩
  · rw [List.take_add, List.mem_append, ht]; rintro (h | h)
    · exact hno h
    · exact hnl h
  · rw [List.take_add, Key.bytesU_append, ht]; exact Key.strChars_snoc hcs hc

theorem take1_sk {L : List (BitVec 8)} {i : Nat} {b0 : BitVec 8} (h : i + 1 ≤ L.length)
    (h0 : L.getD i 0#8 = b0) : (L.drop i).take 1 = [b0] := by
  rw [Key.take_succ_drop L i 0 (by omega), h0, List.take_zero]

theorem take2_sk {L : List (BitVec 8)} {i : Nat} {b0 b1 : BitVec 8} (h : i + 2 ≤ L.length)
    (h0 : L.getD i 0#8 = b0) (h1 : L.getD (i + 1) 0#8 = b1) : (L.drop i).take 2 = [b0, b1] := by
  rw [Key.take_succ_drop L i 1 (by omega), Key.take_succ_drop L (i + 1) 0 (by omega), h0, h1, List.take_zero]

theorem take3_sk {L : List (BitVec 8)} {i : Nat} {b0 b1 b2 : BitVec 8} (h : i + 3 ≤ L.length)
    (h0 : L.getD i 0#8 = b0) (h1 : L.getD (i + 1) 0#8 = b1) (h2 : L.getD (i + 2) 0#8 = b2) :
    (L.drop i).take 3 = [b0, b1, b2] := by
  rw [Key.take_succ_drop L i 2 (by omega), Key.take_succ_drop L (i + 1) 1 (by omega),
    Key.take_succ_drop L (i + 1 + 1) 0 (by omega), h0, h1, show i + 1 + 1 = i + 2 by omega, h2, List.take_zero]

theorem take4_sk {L : List (BitVec 8)} {i : Nat} {b0 b1 b2 b3 : BitVec 8} (h : i + 4 ≤ L.length)
    (h0 : L.getD i 0#8 = b0) (h1 : L.getD (i + 1) 0#8 = b1) (h2 : L.getD (i + 2) 0#8 = b2)
    (h3 : L.getD (i + 3) 0#8 = b3) : (L.drop i).take 4 = [b0, b1, b2, b3] := by
  rw [Key.take_succ_drop L i 3 (by omega), Key.take_succ_drop L (i + 1) 2 (by omega),
    Key.take_succ_drop L (i + 1 + 1) 1 (by omega), Key.take_succ_drop L (i + 1 + 1 + 1) 0 (by omega), h0, h1,
    show i + 1 + 1 = i + 2 by omega, h2, show i + 2 + 1 = i + 3 by omega, h3, List.take_zero]

theorem bytesU2_sk (b0 b1 : BitVec 8) : bytesU [b0, b1] = [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat] := by
  simp only [bytesU, List.map_cons, List.map_nil, Key.u8_eq]

/-- A plain byte. -/
theorem plain_sk {b0 : BitVec 8} (h20 : 32 ≤ b0.toNat) (h80 : b0.toNat < 128) (hq : b0.toNat ≠ 34)
    (hbs : b0.toNat ≠ 92) : 0x0A#8 ∉ [b0] ∧ ∃ c, StrChar (bytesU [b0]) c := by
  obtain ⟨c, hc, he⟩ := PsStr.ascii_plain h20 h80 hq hbs
  refine ⟨nolf_sk (by simp only [List.mem_singleton]; rintro b rfl; omega), c, ?_⟩
  have e : bytesU [b0] = String.utf8EncodeChar c := by
    rw [he]; simp only [bytesU, List.map_cons, List.map_nil, Key.u8_eq]
  rw [e]; exact .unescaped hc.1 hc.2.1 hc.2.2

/-- A short escape `\" \\ \/ \b \f \n \r \t`. -/
theorem short_sk {b0 b1 : BitVec 8} (h0 : b0.toNat = 92)
    (h1 : b1.toNat = 34 ∨ b1.toNat = 92 ∨ b1.toNat = 47 ∨ b1.toNat = 98 ∨ b1.toNat = 102 ∨ b1.toNat = 110 ∨
      b1.toNat = 114 ∨ b1.toNat = 116) :
    0x0A#8 ∉ [b0, b1] ∧ ∃ c, StrChar (bytesU [b0, b1]) c := by
  refine ⟨nolf_sk (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro b (rfl | rfl) <;> omega), ?_⟩
  have hs : ∃ w, PsStr.ShortEsc b1.toNat w := by
    unfold PsStr.ShortEsc
    rcases h1 with h | h | h | h | h | h | h | h
    · exact ⟨34, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨92, Or.inr (Or.inl ⟨h, rfl⟩)⟩
    · exact ⟨47, Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))⟩
    · exact ⟨8, Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))⟩
    · exact ⟨12, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))))⟩
    · exact ⟨10, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))))⟩
    · exact ⟨13, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))))))⟩
    · exact ⟨9, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))))))⟩
  obtain ⟨w, hw⟩ := hs
  obtain ⟨c, hc, -⟩ := PsStr.short_esc hw
  refine ⟨c, ?_⟩
  rw [bytesU2_sk, h0]; exact hc

/-- A UTF-8 sequence of two bytes. -/
theorem u2_sk {b0 b1 : BitVec 8} (h0 : 0xC2 ≤ b0.toNat) (h0' : b0.toNat ≤ 0xDF) (h1 : 0x80 ≤ b1.toNat)
    (h1' : b1.toNat ≤ 0xBF) : 0x0A#8 ∉ [b0, b1] ∧ ∃ c, StrChar (bytesU [b0, b1]) c := by
  refine ⟨nolf_sk (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro b (rfl | rfl) <;> omega), ?_⟩
  obtain ⟨c, hc, he⟩ := PsStr.utf8_2 h0 h0' h1 h1'
  refine ⟨c, ?_⟩
  rw [bytesU2_sk, ← he]; exact .unescaped hc.1 hc.2.1 hc.2.2

/-- A UTF-8 sequence of three bytes. -/
theorem u3_sk {b0 b1 b2 : BitVec 8} (h0 : 0xE0 ≤ b0.toNat) (h0' : b0.toNat ≤ 0xEF) (h1 : 0x80 ≤ b1.toNat)
    (h1' : b1.toNat ≤ 0xBF) (he0 : b0.toNat = 0xE0 → 0xA0 ≤ b1.toNat) (hed : b0.toNat = 0xED → b1.toNat ≤ 0x9F)
    (h2 : 0x80 ≤ b2.toNat) (h2' : b2.toNat ≤ 0xBF) :
    0x0A#8 ∉ [b0, b1, b2] ∧ ∃ c, StrChar (bytesU [b0, b1, b2]) c := by
  refine ⟨nolf_sk (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro b (rfl | rfl | rfl) <;> omega),
    ?_⟩
  obtain ⟨c, hc, he⟩ := PsStr.utf8_3 h0 h0' h1 h1' he0 hed h2 h2'
  refine ⟨c, ?_⟩
  have e : bytesU [b0, b1, b2] = [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat, UInt8.ofNat b2.toNat] := by
    simp only [bytesU, List.map_cons, List.map_nil, Key.u8_eq]
  rw [e, ← he]; exact .unescaped hc.1 hc.2.1 hc.2.2

/-- A UTF-8 sequence of four bytes. -/
theorem u4_sk {b0 b1 b2 b3 : BitVec 8} (h0 : 0xF0 ≤ b0.toNat) (h0' : b0.toNat ≤ 0xF4) (h1 : 0x80 ≤ b1.toNat)
    (h1' : b1.toNat ≤ 0xBF) (hf0 : b0.toNat = 0xF0 → 0x90 ≤ b1.toNat) (hf4 : b0.toNat = 0xF4 → b1.toNat ≤ 0x8F)
    (h2 : 0x80 ≤ b2.toNat) (h2' : b2.toNat ≤ 0xBF) (h3 : 0x80 ≤ b3.toNat) (h3' : b3.toNat ≤ 0xBF) :
    0x0A#8 ∉ [b0, b1, b2, b3] ∧ ∃ c, StrChar (bytesU [b0, b1, b2, b3]) c := by
  refine ⟨nolf_sk (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro b (rfl | rfl | rfl | rfl) <;> omega), ?_⟩
  obtain ⟨c, hc, he⟩ := PsStr.utf8_4 h0 h0' h1 h1' hf0 hf4 h2 h2' h3 h3'
  refine ⟨c, ?_⟩
  have e : bytesU [b0, b1, b2, b3] =
      [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat, UInt8.ofNat b2.toNat, UInt8.ofNat b3.toNat] := by
    simp only [bytesU, List.map_cons, List.map_nil, Key.u8_eq]
  rw [e, ← he]; exact .unescaped hc.1 hc.2.1 hc.2.2

/-- The bytes of a `\uXXXX` escape: `\`, `u`, the four digits. -/
theorem esc6_sk {L : List (BitVec 8)} {i : Nat} (he : EscSk L i) (hl : i + 6 ≤ L.length) :
    bytesU ((L.drop i).take 6) = 0x5C :: 0x75 :: bytesU ((L.drop (i + 2)).take 4) := by
  rw [Key.take_succ_drop L i 5 (by omega), Key.take_succ_drop L (i + 1) 4 (by omega), he.1, he.2]
  rfl

/-- `\uXXXX` of a character that is no surrogate. -/
theorem bmp_char_sk {L : List (BitVec 8)} {i w : Nat} (he : EscSk L i) (hx : HexSk L (i + 2) 4 w)
    (hs : w < 0xD800 ∨ 0xE000 ≤ w) (hl : i + 6 ≤ L.length) :
    ∃ c, StrChar (bytesU ((L.drop i).take 6)) c := by
  obtain ⟨h4, hw⟩ := hexSk_four hx (by omega)
  have hv : (Char.ofNat w).val.toNat = w := PsStr.val_ofNat (PsStr.valid_of (by omega))
  refine ⟨Char.ofNat w, ?_⟩
  rw [esc6_sk he hl]
  exact .unicode (by rw [hv]; exact h4)

/-- `\uXXXX\uYYYY`, a surrogate pair. -/
theorem pair_char_sk {L : List (BitVec 8)} {i hi lo : Nat} (he : EscSk L i) (hx : HexSk L (i + 2) 4 hi)
    (a1 : 0xD800 ≤ hi) (a2 : hi < 0xDC00) (he2 : EscSk L (i + 6)) (hx2 : HexSk L (i + 8) 4 lo)
    (a3 : 0xDC00 ≤ lo) (a4 : lo < 0xE000) (hl : i + 12 ≤ L.length) :
    ∃ c, StrChar (bytesU ((L.drop i).take 12)) c := by
  obtain ⟨h4, -⟩ := hexSk_four hx (by omega)
  obtain ⟨h4', -⟩ := hexSk_four hx2 (by omega)
  have hv : (Char.ofNat (PsStr.pairN hi lo)).val.toNat = 0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00) :=
    PsStr.val_ofNat (PsStr.valid_of (by unfold PsStr.pairN; omega))
  refine ⟨Char.ofNat (PsStr.pairN hi lo), ?_⟩
  have e : (L.drop i).take 12 = (L.drop i).take 6 ++ (L.drop (i + 6)).take 6 := by
    rw [show (12 : Nat) = 6 + 6 from rfl, List.take_add, List.drop_drop]
  rw [e, Key.bytesU_append, esc6_sk he (by omega), esc6_sk he2 (by omega), show i + 6 + 2 = i + 8 by omega]
  exact .surrogatePair h4 h4' a1 a2 a3 a4 hv

/-- A return: `parseStringRest` of the line reads the string, `n = i + 1` bytes. -/
theorem res_sk {x : LineArgs} {i : Nat} {b0 : BitVec 8} {rdi : BitVec 64} (h : InvSk x.L i)
    (hl : i + 1 ≤ x.L.length) (hb : x.L.getD i 0#8 = b0) (h34 : b0.toNat = 34)
    (hdi : rdi = x.p + BitVec.ofNat 64 i) : SkRes x (rdi + 1#64) := by
  obtain ⟨hno, cs, hcs⟩ := h
  have hq : x.L[i] = 0x22#8 := by
    rw [← Option.getD_some (a := x.L[i]) (b := 0#8), ← List.getElem?_eq_getElem, ← List.getD_eq_getElem?_getD, hb]; exact BitVec.eq_of_toNat_eq (by rw [h34]; rfl)
  refine ⟨i + 1, String.ofList cs, by rw [hdi]; exact addr_add _ _ _, hl,
    Key.nolf_quote x.L i (by omega) hno (by rw [hb, h34]), ?_⟩
  exact PsStr.str_end (by omega) hno hq hcs

/-- One more element of the string, with the no-LF fact for the whole prefix. -/
theorem invSk_step' {L : List (BitVec 8)} {i n : Nat} (h : InvSk L i) (hno : 0x0A#8 ∉ L.take (i + n))
    (hc : ∃ c, StrChar (bytesU ((L.drop i).take n)) c) : InvSk L (i + n) := by
  refine invSk_step h rfl ⟨fun hm => hno ?_, hc⟩
  rw [List.take_add, List.mem_append]; exact Or.inr hm

/-! ## Branch conditions on numbers -/

theorem eq8_sk {b : BitVec 8} {n : Nat} (h : b.toNat = n) (_hn : n < 256) : b = BitVec.ofNat 8 n :=
  BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat]; omega)

theorem hexd_sk (b : BitVec 8) (h : (9#32).ult (BitVec.setWidth 32 b - 48#32) = false) :
    ∃ d, BitVec.setWidth 32 b - 48#32 = BitVec.ofNat 32 d ∧ hexValue? (UInt8.ofBitVec b) = some d ∧ d < 16 ∧
      b.toNat ≠ 10 := by
  obtain ⟨e, hx, hd, h10⟩ := Key.hex_lo_digit b h
  exact ⟨_, e, hx, hd, h10⟩

theorem hexl_all_sk (b : BitVec 8) : (5#32).ult ((BitVec.setWidth 32 b ||| 32#32) - 97#32) = false →
    (BitVec.setWidth 32 b ||| 32#32) - 87#32 = BitVec.ofNat 32 ((b.toNat ||| 32) - 87) ∧
    hexValue? (UInt8.ofBitVec b) = some ((b.toNat ||| 32) - 87) ∧ (b.toNat ||| 32) - 87 < 16 ∧ b.toNat ≠ 10 := by
  refine Key.byte_all (P := fun b => (5#32).ult ((BitVec.setWidth 32 b ||| 32#32) - 97#32) = false →
    (BitVec.setWidth 32 b ||| 32#32) - 87#32 = BitVec.ofNat 32 ((b.toNat ||| 32) - 87) ∧
    hexValue? (UInt8.ofBitVec b) = some ((b.toNat ||| 32) - 87) ∧ (b.toNat ||| 32) - 87 < 16 ∧ b.toNat ≠ 10) ?_ b
  decide +kernel

theorem hexl_sk (b : BitVec 8) (h : (5#32).ult ((BitVec.setWidth 32 b ||| 32#32) - 97#32) = false) :
    ∃ d, (BitVec.setWidth 32 b ||| 32#32) - 87#32 = BitVec.ofNat 32 d ∧ hexValue? (UInt8.ofBitVec b) = some d ∧
      d < 16 ∧ b.toNat ≠ 10 := by
  obtain ⟨e, hx, hd, h10⟩ := hexl_all_sk b h
  exact ⟨_, e, hx, hd, h10⟩

/-- `shll $4, %ecx; orl %eax, %ecx`. -/
theorem acc_sk (v d : Nat) (hv : v < 4096) (hd : d < 16) :
    BitVec.ofNat 32 v <<< 4 ||| BitVec.ofNat 32 d = BitVec.ofNat 32 (v * 16 + d) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have e1 : v % 2 ^ 32 * 2 ^ 4 % 2 ^ 32 = v * 16 := by
    rw [Nat.mod_eq_of_lt (show v < 2 ^ 32 by omega)]; omega
  have e2 : d % 2 ^ 32 = d := Nat.mod_eq_of_lt (by omega)
  rw [e1, e2, Key.or_disjoint (k := 4) (by omega) ⟨v, by omega⟩]
  omega

theorem sw64_ofNat_sk (n : Nat) (hn : n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-! ## A tactic: the branch conditions on bytes and numbers, as facts on numbers -/

open Lean Elab Tactic Meta in
/-- Every hypothesis `a = b` whose free variables are all bytes (`BitVec 8`) or numbers (`Nat`) (the branch
conditions `xrun` leaves, after the registers are rewritten to the ghost values) is rewritten to a fact on `Nat`. -/
elab "bvn_sk" : tactic => withMainContext do
  let mut g ← getMainGoal
  let mut ids : Array Ident := #[]
  let mut k := 0
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Eq 3 do continue
    let fvs := (Lean.collectFVars {} ty).fvarIds
    if fvs.isEmpty then continue
    let mut ok := true
    for f in fvs do
      let fty ← whnfR (← inferType (.fvar f))
      let isNat := fty.isConstOf ``Nat
      let mut isB8 := false
      if fty.isAppOfArity ``BitVec 1 then
        let w ← whnf (fty.getArg! 0)
        isB8 := w.rawNatLit? == some 8 || w.nat? == some 8
      unless isNat || isB8 do ok := false
    unless ok do continue
    let nm := Name.mkSimple s!"bvc_{k}"
    k := k + 1
    g ← g.rename d.fvarId nm
    ids := ids.push (mkIdent nm)
  replaceMainGoal [g]
  if ids.isEmpty then return
  evalTactic (← `(tactic| try simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat,
    BitVec.toNat_or, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne, ne_eq,
    BitVec.toNat_eq, Nat.not_lt, Nat.reducePow, Nat.reduceMod] at $ids*))

/-- Every hypothesis without a name (the branch conditions `xrun` leaves) and the goal are rewritten with the
given equations; then the conditions are turned into facts on `Nat`. -/
syntax (name := cndSk) "cnd_sk" " [" term,* "]" : tactic

open Lean Elab Tactic Meta in
@[tactic cndSk] def evalCndSk : Tactic := fun stx => withMainContext do
  let ls : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ←
    stx[2].getSepArgs.mapM fun t => `(Lean.Parser.Tactic.simpLemma| $(⟨t⟩):term)
  let mut g ← getMainGoal
  let mut ids : Array Ident := #[]
  let mut k := 0
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless d.userName.hasMacroScopes do continue
    unless ← isProp d.type do continue
    let nm := Name.mkSimple s!"cnd_{k}"
    k := k + 1
    g ← g.rename d.fvarId nm
    ids := ids.push (mkIdent nm)
  replaceMainGoal [g]
  evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only [$ls,*] at $ids* ⊢))
  evalTactic (← `(tactic| try simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat,
    BitVec.toNat_or, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne, ne_eq,
    BitVec.toNat_eq, Nat.not_lt, Nat.reducePow, Nat.reduceMod] at $ids*))

theorem dec3_sk (j : Nat) (hj : j < 3) :
    BitVec.setWidth 64 (BitVec.ofNat 32 (4 - j) - 1#32) = BitVec.ofNat 64 (3 - j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-! ## The code's two labels at one address -/

variable [XHost]

/-- `pg_skip_str__next` is the address of `pg_skip_str` (a label takes no bytes). -/
theorem next_lab_sk {k : Nat} (hk : XInfixAt skipCode k) :
    Kraken.Labels.label! "pg_skip_str__next" = Kraken.Labels.label! "pg_skip_str" := by
  have h1 := label_addr (j := 1) hk (l := "pg_skip_str__next") rfl
  have h0 := label_addr (j := 0) hk (l := "pg_skip_str") rfl
  rw [h1, h0]
  have hj0 : skipCode[0]? = some (.label "pg_skip_str") := rfl
  have hlt : 0 < skipCode.length := (List.getElem?_eq_some_iff.mp hj0).1
  have hp : Host.prog[k + 0]? = some (.label "pg_skip_str") := by
    rw [(List.isInfixAt_iff_getElem?.mp hk.1) 0 hlt]; rfl
  have hs : Host.exe.program[k + 0]? = some { directive := .label "pg_skip_str", size := 0 } := by
    unfold Host.exe
    rw [Kraken.Layout.apply_getElem?, hp]
    simp only [Option.map_some]
    congr 2
    unfold Kraken.Layout.size
    rw [hp]
  unfold Host.addrOf
  rw [Kraken.Executable.addrOf_succ Host.exe hs]
  simp

/-! ## The cut table -/

inductive CutSk
  /-- the loop head (and the entry): `i` bytes read -/
  | next (i : Nat)
  /-- the digits of `\uXXXX` at `i`: `j` digits read, value `v` -/
  | h1 (i j v : Nat)
  /-- the digits of the low surrogate's `\uYYYY` at `i + 6`, the high surrogate `hi`: `j` digits read, value `v` -/
  | h2 (i hi j v : Nat)

/-- What holds at every cut besides the loop's own facts. -/
def CmnSk (x : LineArgs) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    LineInv x.L ∧ X86WP.RdOK x.p x.L.length ∧ X86WP.RdOK s.regs.rsp.toBitVec 8

def cutsSk (x : LineArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts CutSk where
  lab
    | .next _ => "pg_skip_str"
    | .h1 _ _ _ => "pg_skip_str__h1"
    | .h2 _ _ _ _ => "pg_skip_str__h2"
  pre
    | .next i => fun s => CmnSk x t s ∧ InvSk x.L i ∧ s.regs.rdi.toBitVec = x.p + BitVec.ofNat 64 i
    | .h1 i j v => fun s => CmnSk x t s ∧ InvSk x.L i ∧ 0x0A#8 ∉ x.L.take (i + 2 + j) ∧ j < 4 ∧ EscSk x.L i ∧
        HexSk x.L (i + 2) j v ∧ s.regs.rdi.toBitVec = x.p + BitVec.ofNat 64 (i + 2 + j) ∧
        s.regs.rcx.toBitVec = BitVec.ofNat 64 v ∧ s.regs.r8.toBitVec = BitVec.ofNat 64 (4 - j)
    | .h2 i hi j v => fun s => CmnSk x t s ∧ InvSk x.L i ∧ 0x0A#8 ∉ x.L.take (i + 8 + j) ∧ j < 4 ∧
        EscSk x.L i ∧ HexSk x.L (i + 2) 4 hi ∧ 0xD800 ≤ hi ∧ hi < 0xDC00 ∧ EscSk x.L (i + 6) ∧
        HexSk x.L (i + 8) j v ∧ s.regs.rdi.toBitVec = x.p + BitVec.ofNat 64 (i + 8 + j) ∧
        s.regs.rcx.toBitVec = BitVec.ofNat 64 v ∧ s.regs.r8.toBitVec = BitVec.ofNat 64 (4 - j)
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((x.p ↦ᵣ x.L) ∗ R))
  meas
    | .next i => fun _ => 8 * (x.L.length - i) + 7
    | .h1 i j _ => fun _ => 8 * (x.L.length - i) + 6 - j
    | .h2 i _ j _ => fun _ => 8 * (x.L.length - i) + 2 - j

theorem rd_from_sk {p a : BitVec 64} {N j : Nat} (h : X86WP.RdOK p N) (ha : a = p + BitVec.ofNat 64 j)
    (hj : j ≤ N) (hj64 : j < 2 ^ 64) : X86WP.RdOK a (N - j) := by
  subst ha
  apply h.within
  rw [off_toNat hj64]; omega

/-- A give-up. -/
theorem rej_sk {x : LineArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} {A : SepProp}
    (hm : st.dmem ⊨ A ∗ (x.p ↦ᵣ x.L) ∗ R)
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st)
    (ha : ConLecheX86.Prove.Exit.GiveUp a := by
      first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr rfl)) :
    skC.Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, end_mem hm⟩

/-- A return of `pg_skip_str`. -/
theorem ret_sk {x : LineArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : SkRes x st.regs.rdx.toBitVec)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (x.p ↦ᵣ x.L) ∗ R) :
    skC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  exact ret_mem0 hm

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
theorem r_next_sk {k : Nat} (hk : XInfixAt skipCode k) (x : LineArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (i : Nat) :
    (cutsSk x R ra t).Region (skC.Outcome 0 x R ra t) (.next i) := by
  xenter hk
  obtain ⟨hc, hinv, hdi⟩ := hpre
  have hc' := hc
  obtain ⟨hsp, hsaved, hdf, hkept, hli, hrL, hrS⟩ := hc'
  have hi8 : i + 8 ≤ x.L.length := lf_bound_sk hli hinv.1
  have hL64 : x.L.length < 2 ^ 64 := hli.2
  have r0 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ x.p ↦ᵣ x.L ∗ R) (addr := s.regs.rdi.toBitVec) i .W8
    (by xent) (by simp only [Width.bytes]; omega) hdi
  have r1 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ x.p ↦ᵣ x.L ∗ R) (addr := s.regs.rdi.toBitVec + 1#64)
    (i + 1) .W8 (by xent) (by simp only [Width.bytes]; omega) (by rw [hdi]; exact addr_add _ _ 1)
  have r2 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ x.p ↦ᵣ x.L ∗ R) (addr := s.regs.rdi.toBitVec + 2#64)
    (i + 2) .W8 (by xent) (by simp only [Width.bytes]; omega) (by rw [hdi]; exact addr_add _ _ 2)
  have r3 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ x.p ↦ᵣ x.L ∗ R) (addr := s.regs.rdi.toBitVec + 3#64)
    (i + 3) .W8 (by xent) (by simp only [Width.bytes]; omega) (by rw [hdi]; exact addr_add _ _ 3)
  rw [show Width.W8.bytes = 1 from rfl, Key.load8 x.L i (by omega)] at r0
  rw [show Width.W8.bytes = 1 from rfl, Key.load8 x.L (i + 1) (by omega)] at r1
  rw [show Width.W8.bytes = 1 from rfl, Key.load8 x.L (i + 2) (by omega)] at r2
  rw [show Width.W8.bytes = 1 from rfl, Key.load8 x.L (i + 3) (by omega)] at r3
  generalize hb0 : x.L.getD i 0#8 = b0 at r0
  generalize hb1 : x.L.getD (i + 1) 0#8 = b1 at r1
  generalize hb2 : x.L.getD (i + 2) 0#8 = b2 at r2
  generalize hb3 : x.L.getD (i + 3) 0#8 = b3 at r3
  have l0 : b0.toNat < 256 := b0.isLt
  have l1 : b1.toNat < 256 := b1.isLt
  have l2 : b2.toNat < 256 := b2.isLt
  have l3 : b3.toNat < 256 := b3.isLt
  have hrd : X86WP.RdOK s.regs.rdi.toBitVec (x.L.length - i) := rd_from_sk hrL hdi (by omega) (by omega)
  xrun hk
  all_goals try (xend; exact rej_sk hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept)
  all_goals bvn_sk
  ·
    rw [next_lab_sk hk]
    xcut (.next (i + 1))
    · exact ⟨hc, invSk_step hinv (take1_sk (by omega) hb0) (plain_sk (by omega) (by omega) (by omega) (by omega)),
        by rw [hdi]; exact addr_add _ _ _⟩
    · exact hm
    · omega
  ·
    xend
    rw [hsp] at hm
    exact ret_sk (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      (res_sk hinv (by omega) hb0 (by omega) hdi) hm
  ·
    xcut (.h1 i 0 0)
    · refine ⟨hc, hinv, ?_, by first | omega | trivial, ⟨by rw [hb0]; exact eq8_sk (by omega) (by omega),
        by rw [hb1]; exact eq8_sk (by omega) (by omega)⟩, hexSk_zero _ _, ?_, by first | rfl | trivial,
        by first | rfl | trivial⟩
      · exact nolf1_sk (nolf1_sk hinv.1 (by omega) hb0 (by omega)) (by omega) hb1 (by omega)
      · rw [hdi]; exact addr_add _ _ _
    · exact hm
    · omega
  ·
    rw [next_lab_sk hk]
    xcut (.next (i + 2))
    · exact ⟨hc, invSk_step hinv (take2_sk (by omega) hb0 hb1) (short_sk (by omega) (by omega)),
        by rw [hdi]; exact addr_add _ _ _⟩
    · exact hm
    · omega
  ·
    rw [next_lab_sk hk]
    xcut (.next (i + 2))
    · exact ⟨hc, invSk_step hinv (take2_sk (by omega) hb0 hb1) (short_sk (by omega) (by omega)),
        by rw [hdi]; exact addr_add _ _ _⟩
    · exact hm
    · omega
  ·
    rw [next_lab_sk hk]
    xcut (.next (i + 2))
    · exact ⟨hc, invSk_step hinv (take2_sk (by omega) hb0 hb1) (short_sk (by omega) (by omega)),
        by rw [hdi]; exact addr_add _ _ _⟩
    · exact hm
    · omega
  ·
    rw [next_lab_sk hk]
    xcut (.next (i + 2))
    · exact ⟨hc, invSk_step hinv (take2_sk (by omega) hb0 hb1) (short_sk (by omega) (by omega)),
        by rw [hdi]; exact addr_add _ _ _⟩
    · exact hm
    · omega
  ·
    rw [next_lab_sk hk]
    xcut (.next (i + 2))
    · exact ⟨hc, invSk_step hinv (take2_sk (by omega) hb0 hb1) (short_sk (by omega) (by omega)),
        by rw [hdi]; exact addr_add _ _ _⟩
    · exact hm
    · omega
  ·
    rw [next_lab_sk hk]
    xcut (.next (i + 2))
    · exact ⟨hc, invSk_step hinv (take2_sk (by omega) hb0 hb1) (short_sk (by omega) (by omega)),
        by rw [hdi]; exact addr_add _ _ _⟩
    · exact hm
    · omega
  ·
    rw [next_lab_sk hk]
    xcut (.next (i + 2))
    · exact ⟨hc, invSk_step hinv (take2_sk (by omega) hb0 hb1) (short_sk (by omega) (by omega)),
        by rw [hdi]; exact addr_add _ _ _⟩
    · exact hm
    · omega
  ·
    rw [next_lab_sk hk]
    xcut (.next (i + 2))
    · exact ⟨hc, invSk_step hinv (take2_sk (by omega) hb0 hb1) (short_sk (by omega) (by omega)),
        by rw [hdi]; exact addr_add _ _ _⟩
    · exact hm
    · omega
  ·
    rw [next_lab_sk hk]
    xcut (.next (i + 2))
    · exact ⟨hc, invSk_step hinv (take2_sk (by omega) hb0 hb1) (u2_sk (by omega) (by omega) (by omega) (by omega)),
        by rw [hdi]; exact addr_add _ _ _⟩
    · exact hm
    · omega
  ·
    rw [next_lab_sk hk]
    xcut (.next (i + 3))
    · exact ⟨hc, invSk_step hinv (take3_sk (by omega) hb0 hb1 hb2) (u3_sk (by omega) (by omega) (by omega) (by omega) (fun _ => by omega) (fun _ => by omega) (by omega) (by omega)),
        by rw [hdi]; exact addr_add _ _ _⟩
    · exact hm
    · omega
  ·
    rw [next_lab_sk hk]
    xcut (.next (i + 4))
    · exact ⟨hc, invSk_step hinv (take4_sk (by omega) hb0 hb1 hb2 hb3) (u4_sk (by omega) (by omega) (by omega) (by omega) (fun _ => by omega) (fun _ => by omega) (by omega) (by omega) (by omega) (by omega)),
        by rw [hdi]; exact addr_add _ _ _⟩
    · exact hm
    · omega
  ·
    rw [next_lab_sk hk]
    xcut (.next (i + 4))
    · exact ⟨hc, invSk_step hinv (take4_sk (by omega) hb0 hb1 hb2 hb3) (u4_sk (by omega) (by omega) (by omega) (by omega) (fun _ => by omega) (fun _ => by omega) (by omega) (by omega) (by omega) (by omega)),
        by rw [hdi]; exact addr_add _ _ _⟩
    · exact hm
    · omega
  ·
    rw [next_lab_sk hk]
    xcut (.next (i + 4))
    · exact ⟨hc, invSk_step hinv (take4_sk (by omega) hb0 hb1 hb2 hb3) (u4_sk (by omega) (by omega) (by omega) (by omega) (fun _ => by omega) (fun _ => by omega) (by omega) (by omega) (by omega) (by omega)),
        by rw [hdi]; exact addr_add _ _ _⟩
    · exact hm
    · omega
  ·
    rw [next_lab_sk hk]
    xcut (.next (i + 3))
    · exact ⟨hc, invSk_step hinv (take3_sk (by omega) hb0 hb1 hb2) (u3_sk (by omega) (by omega) (by omega) (by omega) (fun _ => by omega) (fun _ => by omega) (by omega) (by omega)),
        by rw [hdi]; exact addr_add _ _ _⟩
    · exact hm
    · omega
  ·
    rw [next_lab_sk hk]
    xcut (.next (i + 3))
    · exact ⟨hc, invSk_step hinv (take3_sk (by omega) hb0 hb1 hb2) (u3_sk (by omega) (by omega) (by omega) (by omega) (fun _ => by omega) (fun _ => by omega) (by omega) (by omega)),
        by rw [hdi]; exact addr_add _ _ _⟩
    · exact hm
    · omega

set_option maxHeartbeats 4000000 in
theorem r_h1_sk {k : Nat} (hk : XInfixAt skipCode k) (x : LineArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (i j v : Nat) :
    (cutsSk x R ra t).Region (skC.Outcome 0 x R ra t) (.h1 i j v) := by
  xenter hk
  obtain ⟨hc, hinv, hnolf, hj4, hesc, hx, hdi, hcx, hr8⟩ := hpre
  have hc' := hc
  obtain ⟨hsp, hsaved, hdf, hkept, hli, hrL, hrS⟩ := hc'
  have hi8 : i + 2 + j + 8 ≤ x.L.length := lf_bound_sk hli hnolf
  have hL64 : x.L.length < 2 ^ 64 := hli.2
  have hv : v < 4096 := by
    have h1 := hx.2
    have h2 : 16 ^ j ≤ 16 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : (16 : Nat) ^ 3 = 4096 := rfl
    omega
  have r0 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ x.p ↦ᵣ x.L ∗ R) (addr := s.regs.rdi.toBitVec)
    (i + 2 + j) .W8 (by xent) (by simp only [Width.bytes]; omega) hdi
  have r1 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ x.p ↦ᵣ x.L ∗ R) (addr := (s.regs.rdi.toBitVec + 1#64))
    (i + 2 + j + 1) .W8 (by xent) (by simp only [Width.bytes]; omega) (by rw [hdi]; exact addr_add _ _ 1)
  have r2 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ x.p ↦ᵣ x.L ∗ R) (addr := (s.regs.rdi.toBitVec + 2#64))
    (i + 2 + j + 2) .W8 (by xent) (by simp only [Width.bytes]; omega) (by rw [hdi]; exact addr_add _ _ 2)
  rw [show Width.W8.bytes = 1 from rfl, Key.load8 x.L (i + 2 + j) (by omega)] at r0
  rw [show Width.W8.bytes = 1 from rfl, Key.load8 x.L (i + 2 + j + 1) (by omega)] at r1
  rw [show Width.W8.bytes = 1 from rfl, Key.load8 x.L (i + 2 + j + 2) (by omega)] at r2
  generalize hb0 : x.L.getD (i + 2 + j) 0#8 = b0 at r0
  generalize hb1 : x.L.getD (i + 2 + j + 1) 0#8 = b1 at r1
  generalize hb2 : x.L.getD (i + 2 + j + 2) 0#8 = b2 at r2
  have l0 : b0.toNat < 256 := b0.isLt
  have l1 : b1.toNat < 256 := b1.isLt
  have l2 : b2.toNat < 256 := b2.isLt
  have hrd : X86WP.RdOK s.regs.rdi.toBitVec (x.L.length - (i + 2 + j)) :=
    rd_from_sk hrL hdi (by omega) (by omega)
  xrun hk
  all_goals try (xend; exact rej_sk hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept)
  all_goals
    first
      | (have hD : (9#32).ult (BitVec.setWidth 32 b0 - 48#32) = false := by assumption
         obtain ⟨d, hdE, hdx, hd16, hd10⟩ := hexd_sk b0 hD)
      | (have hD : (5#32).ult ((BitVec.setWidth 32 b0 ||| 32#32) - 97#32) = false := by assumption
         obtain ⟨d, hdE, hdx, hd16, hd10⟩ := hexl_sk b0 hD)
    have e1 := Key.sw32_ofNat64 v (by omega)
    have e2 := Key.sw32_ofNat64 (4 - j) (by omega)
    have e3 := acc_sk v d hv hd16
    cnd_sk [hdE, hcx, hr8, e1, e2, e3]
  ·
    xcut (.h1 i (j + 1) (v * 16 + d))
    · refine ⟨hc, hinv, ?_, by omega, hesc, hexSk_step hx (show i + 2 + j < x.L.length by omega) hb0 hdx, ?_,
        sw64_ofNat_sk _ (by omega), dec3_sk j (by omega)⟩
      · exact nolf1_sk (p := i + 2 + j) hnolf (by omega) hb0 hd10
      · rw [hdi, addr_add, Nat.add_assoc (i + 2) j 1]
    · exact hm
    · omega
  ·
    obtain rfl : j = 3 := by omega
    rw [next_lab_sk hk]
    xcut (.next (i + 6))
    · refine ⟨hc, invSk_step' hinv ?_ (bmp_char_sk hesc (hexSk_step hx (by omega) hb0 hdx) (by omega) (by omega)),
        ?_⟩
      · have h := nolf1_sk hnolf (by omega) hb0 hd10
        rwa [show i + 2 + 3 + 1 = i + 6 by omega] at h
      · rw [hdi, addr_add]
    · exact hm
    · omega
  ·
    obtain rfl : j = 3 := by omega
    rw [next_lab_sk hk]
    xcut (.next (i + 6))
    · refine ⟨hc, invSk_step' hinv ?_ (bmp_char_sk hesc (hexSk_step hx (by omega) hb0 hdx) (by omega) (by omega)),
        ?_⟩
      · have h := nolf1_sk hnolf (by omega) hb0 hd10
        rwa [show i + 2 + 3 + 1 = i + 6 by omega] at h
      · rw [hdi, addr_add]
    · exact hm
    · omega
  ·
    obtain rfl : j = 3 := by omega
    xcut (.h2 i (v * 16 + d) 0 0)
    · refine ⟨hc, hinv, ?_, by first | omega | trivial, hesc, hexSk_step hx (by omega) hb0 hdx, by omega, by omega,
        ⟨?_, ?_⟩, hexSk_zero _ _, ?_, by first | rfl | trivial, by first | rfl | trivial⟩
      · have h1 := nolf1_sk hnolf (by omega) hb0 hd10
        have h2 := nolf1_sk h1 (by omega) hb1 (by omega)
        have h3 := nolf1_sk h2 (b := b2) (by omega)
          (by rw [show i + 2 + 3 + 1 + 1 = i + 2 + 3 + 2 by omega]; exact hb2) (by omega)
        rwa [show i + 2 + 3 + 1 + 1 + 1 = i + 8 + 0 by omega] at h3
      · rw [show i + 6 = i + 2 + 3 + 1 by omega, hb1]; exact eq8_sk (by omega) (by omega)
      · rw [show i + 6 + 1 = i + 2 + 3 + 2 by omega, hb2]; exact eq8_sk (by omega) (by omega)
      · rw [hdi, addr_add]
    · exact hm
    · omega
  ·
    xcut (.h1 i (j + 1) (v * 16 + d))
    · refine ⟨hc, hinv, ?_, by omega, hesc, hexSk_step hx (show i + 2 + j < x.L.length by omega) hb0 hdx, ?_,
        sw64_ofNat_sk _ (by omega), dec3_sk j (by omega)⟩
      · exact nolf1_sk (p := i + 2 + j) hnolf (by omega) hb0 hd10
      · rw [hdi, addr_add, Nat.add_assoc (i + 2) j 1]
    · exact hm
    · omega
  ·
    obtain rfl : j = 3 := by omega
    rw [next_lab_sk hk]
    xcut (.next (i + 6))
    · refine ⟨hc, invSk_step' hinv ?_ (bmp_char_sk hesc (hexSk_step hx (by omega) hb0 hdx) (by omega) (by omega)),
        ?_⟩
      · have h := nolf1_sk hnolf (by omega) hb0 hd10
        rwa [show i + 2 + 3 + 1 = i + 6 by omega] at h
      · rw [hdi, addr_add]
    · exact hm
    · omega
  ·
    obtain rfl : j = 3 := by omega
    rw [next_lab_sk hk]
    xcut (.next (i + 6))
    · refine ⟨hc, invSk_step' hinv ?_ (bmp_char_sk hesc (hexSk_step hx (by omega) hb0 hdx) (by omega) (by omega)),
        ?_⟩
      · have h := nolf1_sk hnolf (by omega) hb0 hd10
        rwa [show i + 2 + 3 + 1 = i + 6 by omega] at h
      · rw [hdi, addr_add]
    · exact hm
    · omega
  ·
    obtain rfl : j = 3 := by omega
    xcut (.h2 i (v * 16 + d) 0 0)
    · refine ⟨hc, hinv, ?_, by first | omega | trivial, hesc, hexSk_step hx (by omega) hb0 hdx, by omega, by omega,
        ⟨?_, ?_⟩, hexSk_zero _ _, ?_, by first | rfl | trivial, by first | rfl | trivial⟩
      · have h1 := nolf1_sk hnolf (by omega) hb0 hd10
        have h2 := nolf1_sk h1 (by omega) hb1 (by omega)
        have h3 := nolf1_sk h2 (b := b2) (by omega)
          (by rw [show i + 2 + 3 + 1 + 1 = i + 2 + 3 + 2 by omega]; exact hb2) (by omega)
        rwa [show i + 2 + 3 + 1 + 1 + 1 = i + 8 + 0 by omega] at h3
      · rw [show i + 6 = i + 2 + 3 + 1 by omega, hb1]; exact eq8_sk (by omega) (by omega)
      · rw [show i + 6 + 1 = i + 2 + 3 + 2 by omega, hb2]; exact eq8_sk (by omega) (by omega)
      · rw [hdi, addr_add]
    · exact hm
    · omega

set_option maxHeartbeats 4000000 in
theorem r_h2_sk {k : Nat} (hk : XInfixAt skipCode k) (x : LineArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (i hi j v : Nat) :
    (cutsSk x R ra t).Region (skC.Outcome 0 x R ra t) (.h2 i hi j v) := by
  xenter hk
  obtain ⟨hc, hinv, hnolf, hj4, hesc, hx, a1, a2, hesc2, hx2, hdi, hcx, hr8⟩ := hpre
  have hc' := hc
  obtain ⟨hsp, hsaved, hdf, hkept, hli, hrL, hrS⟩ := hc'
  have hi8 : i + 8 + j + 8 ≤ x.L.length := lf_bound_sk hli hnolf
  have hL64 : x.L.length < 2 ^ 64 := hli.2
  have hv : v < 4096 := by
    have h1 := hx2.2
    have h2 : 16 ^ j ≤ 16 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : (16 : Nat) ^ 3 = 4096 := rfl
    omega
  have r0 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ x.p ↦ᵣ x.L ∗ R) (addr := s.regs.rdi.toBitVec)
    (i + 8 + j) .W8 (by xent) (by simp only [Width.bytes]; omega) hdi
  rw [show Width.W8.bytes = 1 from rfl, Key.load8 x.L (i + 8 + j) (by omega)] at r0
  generalize hb0 : x.L.getD (i + 8 + j) 0#8 = b0 at r0
  have l0 : b0.toNat < 256 := b0.isLt
  have hrd : X86WP.RdOK s.regs.rdi.toBitVec (x.L.length - (i + 8 + j)) :=
    rd_from_sk hrL hdi (by omega) (by omega)
  xrun hk
  all_goals try (xend; exact rej_sk hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept)
  all_goals
    first
      | (have hD : (9#32).ult (BitVec.setWidth 32 b0 - 48#32) = false := by assumption
         obtain ⟨d, hdE, hdx, hd16, hd10⟩ := hexd_sk b0 hD)
      | (have hD : (5#32).ult ((BitVec.setWidth 32 b0 ||| 32#32) - 97#32) = false := by assumption
         obtain ⟨d, hdE, hdx, hd16, hd10⟩ := hexl_sk b0 hD)
    have e1 := Key.sw32_ofNat64 v (by omega)
    have e2 := Key.sw32_ofNat64 (4 - j) (by omega)
    have e3 := acc_sk v d hv hd16
    cnd_sk [hdE, hcx, hr8, e1, e2, e3]
  ·
    xcut (.h2 i hi (j + 1) (v * 16 + d))
    · refine ⟨hc, hinv, ?_, by omega, hesc, hx, a1, a2, hesc2,
        hexSk_step hx2 (show i + 8 + j < x.L.length by omega) hb0 hdx, ?_,
        sw64_ofNat_sk _ (by omega), dec3_sk j (by omega)⟩
      · exact nolf1_sk (p := i + 8 + j) hnolf (by omega) hb0 hd10
      · rw [hdi, addr_add, Nat.add_assoc (i + 8) j 1]
    · exact hm
    · omega
  ·
    obtain rfl : j = 3 := by omega
    rw [next_lab_sk hk]
    xcut (.next (i + 12))
    · refine ⟨hc, invSk_step' hinv ?_ (pair_char_sk hesc hx a1 a2 hesc2 (hexSk_step hx2 (by omega) hb0 hdx)
        (by omega) (by omega) (by omega)), ?_⟩
      · have h := nolf1_sk hnolf (by omega) hb0 hd10
        rwa [show i + 8 + 3 + 1 = i + 12 by omega] at h
      · rw [hdi, addr_add]
    · exact hm
    · omega
  ·
    xcut (.h2 i hi (j + 1) (v * 16 + d))
    · refine ⟨hc, hinv, ?_, by omega, hesc, hx, a1, a2, hesc2,
        hexSk_step hx2 (show i + 8 + j < x.L.length by omega) hb0 hdx, ?_,
        sw64_ofNat_sk _ (by omega), dec3_sk j (by omega)⟩
      · exact nolf1_sk (p := i + 8 + j) hnolf (by omega) hb0 hd10
      · rw [hdi, addr_add, Nat.add_assoc (i + 8) j 1]
    · exact hm
    · omega
  ·
    obtain rfl : j = 3 := by omega
    rw [next_lab_sk hk]
    xcut (.next (i + 12))
    · refine ⟨hc, invSk_step' hinv ?_ (pair_char_sk hesc hx a1 a2 hesc2 (hexSk_step hx2 (by omega) hb0 hdx)
        (by omega) (by omega) (by omega)), ?_⟩
      · have h := nolf1_sk hnolf (by omega) hb0 hd10
        rwa [show i + 8 + 3 + 1 = i + 12 by omega] at h
      · rw [hdi, addr_add]
    · exact hm
    · omega

/-- **`pg_skip_str` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem pgSkipStr_meets_code {k : Nat} (hk : XInfixAt skipCode k) :
    skC.Meets 0 (Kraken.Labels.label! "pg_skip_str") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cutsSk x R ra t).runs_label (fun
      | .next i => r_next_sk hk x R ra t i
      | .h1 i j v => r_h1_sk hk x R ra t i j v
      | .h2 i hi j v => r_h2_sk hk x R ra t i hi j v)
    (.next 0) rfl ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs.2, hacc,
      hstk.ret (by decide)⟩, invSk_zero _, hargs.1.trans (by simp)⟩ hmem

end ConLecheX86.Prove.F1.PgMeta
