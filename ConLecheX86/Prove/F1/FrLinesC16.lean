import ConLecheX86.Prove.F1.FrParseCutsC16

open Kraken.X64

open X86WP X86WP.Heap
open ConLecheX86.Model ConLecheX86.Model.Parse
open ConLecheX86.Prove.F1.Lines ConLecheX86.Prove.F1.PsView ConLecheX86.Prove.F1.FrViewC16

namespace ConLecheX86.Prove.F1.FrParseC16

/-! ## Helpers (private) -/

private theorem ofBitVec_eq_lf {a : BitVec 8} (h : UInt8.ofBitVec a = 10) : a = 0x0A#8 := by
  have := congrArg UInt8.toBitVec h
  simpa using this

private theorem bytesU_append' (a b : List (BitVec 8)) : bytesU (a ++ b) = bytesU a ++ bytesU b := by
  simp [bytesU]

private theorem bytesU_take' (L : List (BitVec 8)) (k : Nat) : bytesU (L.take k) = (bytesU L).take k := by
  simp [bytesU, List.map_take]

private theorem bytesU_drop' (L : List (BitVec 8)) (k : Nat) : bytesU (L.drop k) = (bytesU L).drop k := by
  simp [bytesU, List.map_drop]

private theorem bytesU_getLast' (L : List (BitVec 8)) :
    (bytesU L).getLast? = L.getLast?.map UInt8.ofBitVec := by
  simp [bytesU, List.getLast?_map]

private theorem takeWhile_lf' {hd : List UInt8} (h : (10 : UInt8) ∉ hd) (r : List UInt8) :
    (hd ++ 10 :: r).takeWhile (· != 10) = hd := by
  induction hd with
  | nil => simp
  | cons c hd ih =>
    have hc : c ≠ 10 := fun e => h (by simp [e])
    have hl : (10 : UInt8) ∉ hd := fun e => h (by simp [e])
    simp [hc, ih hl]

/-- The first of the lines at `L` is the line at `L`'s start, the others lie after its LF. -/
private theorem linesAt_cons' {hd : List UInt8} {rest : List (List UInt8)} {L : List (BitVec 8)}
    (h : LinesAt (hd :: rest) L) :
    LineAt L ∧ line L = hd ∧ LinesAt rest (L.drop (hd.length + 1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hlen : (enc (hd :: rest)).length = hd.length + 1 + (enc rest).length := by simp; omega
  have hL : bytesU L = hd ++ 10 :: (enc rest ++ (bytesU L).drop (enc (hd :: rest)).length) := by
    conv => lhs; rw [← List.take_append_drop (enc (hd :: rest)).length (bytesU L)]
    rw [h2, enc_cons]; simp
  have hhd : (10 : UInt8) ∉ hd := h1 hd (by simp)
  refine ⟨⟨⟨hd.length, ?_, ?_⟩, h4⟩, ?_, ⟨fun l hl => h1 l (by simp [hl]), ?_, ?_, ?_⟩⟩
  · have hlt : hd.length < L.length := by omega
    have : (bytesU L)[hd.length]? = some 10 := by rw [hL]; simp
    rw [bytesU, List.getElem?_map, List.getElem?_eq_getElem hlt] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [List.getElem?_eq_getElem hlt, ofBitVec_eq_lf this]
  · omega
  · unfold line; rw [hL]; exact takeWhile_lf' hhd _
  · rw [bytesU_drop', hL]
    simp
  · simp; omega
  · simp; omega

private theorem getLast_take' {B : List (BitVec 8)} {qo : Nat} (hq : 0 < qo) (hle : qo ≤ B.length)
    (h : B[qo - 1]? = some 0x0A#8) : (bytesU (B.take qo)).getLast? = some 10 := by
  rw [bytesU_getLast', List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left hle,
    List.getElem?_take_of_lt (by omega), h]
  rfl

private theorem enc_tail' {B : List (BitVec 8)} {qo : Nat} (hq : qo < B.length) :
    enc (splitLines (bytesU (B.drop qo))) = bytesU (tailOf B qo) := by
  have hlast : (B.drop qo).getLast? = B.getLast? := by
    rw [List.getLast?_drop, ite_eq_right (by omega)]
  unfold tailOf
  by_cases hl : B.getLast? = some 0x0A#8
  · rw [ite_eq_left hl, List.append_nil]
    apply enc_splitLines_lf; right; rw [bytesU_getLast', hlast, hl]; rfl
  · rw [ite_eq_right hl, bytesU_append']
    rw [enc_splitLines_nlf]
    · rfl
    · intro he
      have := congrArg List.length he
      simp [bytesU_length] at this
      omega
    · rw [bytesU_getLast', hlast]; intro h; apply hl
      cases hB : B.getLast? with
      | none => rw [hB] at h; simp at h
      | some a => rw [hB] at h; simp only [Option.map_some, Option.some.injEq] at h; rw [ofBitVec_eq_lf h]

private theorem tailOf_length' (B : List (BitVec 8)) (qo : Nat) :
    (tailOf B qo).length = B.length - qo + (if B.getLast? = some 0x0A#8 then 0 else 1) := by
  unfold tailOf
  split <;> simp

/-- The stream's lines are the main region's, then the tail's. -/
theorem lines_split {B : List (BitVec 8)} {qo : Nat} (h : SplitPt B qo) :
    splitLines (bytesU B) = splitLines (bytesU (B.take qo)) ++ splitLines (bytesU (B.drop qo)) := by
  by_cases hq : qo = 0
  · subst hq; rfl
  · rcases h with h | ⟨hle, hlf⟩
    · exact absurd h hq
    · conv => lhs; rw [← List.take_append_drop qo B]
      rw [bytesU_append']
      exact splitLines_append _ (getLast_take' (by omega) (by omega) hlf)

/-- A main region that is not empty: its first line `hd` is the line at the stream's start (`pg_line`'s view), and
its other lines `rest` lie after `hd`'s LF, with the reader's margin (`ps_lines`' view), up to `qo`. -/
theorem main_lines {B : List (BitVec 8)} {qo : Nat} (h : SplitPt B qo) (hq0 : 0 < qo) (hB : B.length < 2 ^ 64) :
    ∃ hd rest, splitLines (bytesU (B.take qo)) = hd :: rest ∧ LineAt B ∧ line B = hd ∧
      LinesAt rest (B.drop (hd.length + 1)) ∧ hd.length + 1 + (enc rest).length = qo := by
  rcases h with h0 | ⟨hle, hlf⟩
  · omega
  have hA : (bytesU (B.take qo)).getLast? = some 10 := getLast_take' hq0 (by omega) hlf
  have hne : bytesU (B.take qo) ≠ [] := by
    intro he; rw [he] at hA; simp at hA
  obtain ⟨hd, rest, hs⟩ := splitLines_cons_of_ne_nil hne
  have henc : enc (hd :: rest) = bytesU (B.take qo) := by rw [← hs]; exact enc_splitLines_lf (Or.inr hA)
  have hlenA : (bytesU (B.take qo)).length = qo := by
    rw [bytesU_length, List.length_take]; omega
  have hLs : LinesAt (hd :: rest) B := by
    refine ⟨?_, ?_, ?_, hB⟩
    · rw [← hs]; exact splitLines_noLF
    · rw [henc, hlenA, ← bytesU_take']
    · rw [henc, hlenA]; exact hle
  obtain ⟨hla, hli, hlr⟩ := linesAt_cons' hLs
  refine ⟨hd, rest, hs, hla, hli, hlr, ?_⟩
  have := congrArg List.length henc
  rw [hlenA, enc_cons] at this
  simp at this; omega

/-- The tail's lines lie in TAIL with the reader's margin, and fill the copy. -/
theorem tail_lines {B T : List (BitVec 8)} {qo pb : Nat} (hq : qo < B.length) (hT : T.length = pb)
    (hc : B.length - qo + 65 ≤ pb) (htk : T.take (tailOf B qo).length = tailOf B qo) (hpb : pb < 2 ^ 64) :
    LinesAt (splitLines (bytesU (B.drop qo))) T ∧
      (enc (splitLines (bytesU (B.drop qo)))).length = (tailOf B qo).length := by
  have he := enc_tail' hq
  have hlen : (enc (splitLines (bytesU (B.drop qo)))).length = (tailOf B qo).length := by
    rw [he, bytesU_length]
  refine ⟨⟨splitLines_noLF, ?_, ?_, ?_⟩, hlen⟩
  · rw [hlen, ← bytesU_take', htk, he]
  · rw [hlen, tailOf_length', hT]; split <;> omega
  · rw [hT]; exact hpb

/-- No main region: the stream's first line `hd` is the line at TAIL's start (`pg_line`'s view), the other lines
lie after its LF in TAIL (`ps_lines`' view), up to the copy's end. -/
theorem tail_head {B T : List (BitVec 8)} {pb : Nat} (hn : 0 < B.length) (hT : T.length = pb)
    (hc : B.length + 65 ≤ pb) (htk : T.take (tailOf B 0).length = tailOf B 0) (hpb : pb < 2 ^ 64) :
    ∃ hd rest, splitLines (bytesU B) = hd :: rest ∧ LineAt T ∧ line T = hd ∧
      LinesAt rest (T.drop (hd.length + 1)) ∧ hd.length + 1 + (enc rest).length = (tailOf B 0).length := by
  have hne : bytesU B ≠ [] := by
    intro he
    have := congrArg List.length he
    rw [bytesU_length, List.length_nil] at this
    omega
  obtain ⟨hd, rest, hs⟩ := splitLines_cons_of_ne_nil hne
  obtain ⟨hLs, hlen⟩ := tail_lines (B := B) (qo := 0) hn hT (by rw [Nat.sub_zero]; exact hc) htk hpb
  rw [List.drop_zero, hs] at hLs hlen
  obtain ⟨hla, hli, hlr⟩ := linesAt_cons' hLs
  refine ⟨hd, rest, hs, hla, hli, hlr, ?_⟩
  rw [← hlen, enc_cons]; simp; omega

/-- The copy's length. -/
theorem tailOf_length (B : List (BitVec 8)) (qo : Nat) :
    (tailOf B qo).length = B.length - qo + (if B.getLast? = some 0x0A#8 then 0 else 1) := by
  exact tailOf_length' B qo

end ConLecheX86.Prove.F1.FrParseC16
