import ConLecheX86.M6.Pins
import ConLeche.Verify.Scan.Proof.JsonParse

namespace ConLecheX86.Prove.Pins.Str

/-- The reader's bytes up to the closing quote, when none of the first `n` bytes is a backslash and the rest is
`l.drop n`: M6's `strBody` (from any accumulator) reads the same bytes, and the body holds no backslash. -/
theorem strBody_noesc {l : List UInt8} {n : Nat} {body r : List UInt8}
    (h : ConLeche.Json.strBody l = some (body, r)) (hr : r = l.drop n) (hb : (92 : UInt8) ∉ l.take n) :
    (∀ acc, ConLecheX86.Model.Pins.strBody acc l =
      (String.fromUTF8? ⟨(acc.reverse ++ body).toArray⟩).map fun s => (s, r)) ∧ (92 : UInt8) ∉ body := by
  induction l generalizing n body r with
  | nil => simp [ConLeche.Json.strBody] at h
  | cons c l ih =>
    have hn : n ≠ 0 := by
      intro hn0
      have := ConLeche.Json.strBody_length h
      rw [hr, hn0, List.drop_zero] at this
      exact absurd this (Nat.lt_irrefl _)
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [List.take_succ_cons, List.mem_cons, not_or] at hb
    obtain ⟨hc92, hb'⟩ := hb
    rw [List.drop_succ_cons] at hr
    unfold ConLeche.Json.strBody at h
    by_cases h34 : c = 0x22
    · subst h34
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun acc => ?_, by simp⟩
      simp [ConLecheX86.Model.Pins.strBody]
    · have hc34 : (c == 0x22) = false := by simpa using h34
      have hc5C : (c == 0x5C) = false := by
        have : c ≠ 0x5C := fun e => hc92 (e ▸ rfl)
        simpa using this
      simp only [hc34, hc5C, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hlt : c < 0x20
      · simp [hlt] at h
      · simp only [hlt, ↓reduceIte, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
        obtain ⟨body', r', hs, rfl, rfl⟩ := h
        obtain ⟨ih1, ih2⟩ := ih hs hr hb'
        refine ⟨fun acc => ?_, ?_⟩
        · have hsb : ConLecheX86.Model.Pins.strByte c = true := by
            have h32 : (32 : UInt8) ≤ c := by
              rw [UInt8.not_lt] at hlt; exact hlt
            have h92 : c ≠ 92 := fun e => hc92 (e ▸ rfl)
            simp only [ConLecheX86.Model.Pins.strByte, h32, decide_true, Bool.true_and,
              Bool.and_eq_true, bne_iff_ne, ne_eq]
            exact ⟨h34, h92⟩
          have hc34' : (c == 34) = false := hc34
          simp only [ConLecheX86.Model.Pins.strBody, hc34', hsb, Bool.false_eq_true, ↓reduceIte]
          rw [ih1 (c :: acc)]
          simp
        · simp only [List.mem_cons, not_or]
          exact ⟨hc92, ih2⟩

/-- A list whose every element passes `p`: `takeWhile p` keeps it all, `dropWhile p` leaves nothing. -/
theorem tw_all {α : Type} {p : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = true) →
    l.takeWhile p = l ∧ l.dropWhile p = []
  | [], _ => ⟨rfl, rfl⟩
  | a :: l, h => by
    have ha : p a = true := h a List.mem_cons_self
    obtain ⟨h1, h2⟩ := tw_all (l := l) (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.takeWhile_cons, List.dropWhile_cons, ha, ↓reduceIte, h1, h2]
    exact ⟨trivial, trivial⟩

/-- A string body without a backslash is decoded as its UTF-8 bytes. -/
theorem unescape_noesc {body : List UInt8} (hb : (92 : UInt8) ∉ body) :
    ConLeche.Json.unescape body = String.fromUTF8? ⟨body.toArray⟩ := by
  cases body with
  | nil =>
    rw [ConLeche.Json.unescape.eq_def]
    simp only [String.fromUTF8?]
    have hv : ({ data := #[] } : ByteArray).IsValidUTF8 := ByteArray.isValidUTF8_empty
    simp only [hv, ↓reduceDIte]
    rfl
  | cons c l =>
    have hall : ∀ x ∈ c :: l, (x != 0x5C) = true := by
      intro x hx
      have : x ≠ 0x5C := fun e => hb (e ▸ hx)
      simpa using this
    obtain ⟨htw, hdw⟩ := tw_all hall
    have hc : (c == 0x5C) = false := by
      have := hall c List.mem_cons_self
      simpa using this
    rw [ConLeche.Json.unescape.eq_def]
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rw [htw, hdw]
    cases hf : String.fromUTF8? ⟨⟨c :: l⟩⟩ with
    | none => rfl
    | some s =>
      rw [ConLeche.Json.unescape.eq_def]
      simp

/-- **No backslash in the consumed bytes: M6's reader reads the same string and stops at the same place.**
`parseStringRest l` (the bytes after an opening quote) reads `str` and leaves `l.drop n`, and none of the first
`n` bytes of `l` is a backslash: then M6's `rdStr` on the quote and `l` reads `str` and leaves `l.drop n`. -/
theorem rdStr_of_parse {l : List UInt8} {str : String} {n : Nat}
    (h : ConLeche.Json.parseStringRest l = some (str, l.drop n))
    (hb : (92 : UInt8) ∉ l.take n) :
    ConLecheX86.Model.Pins.rdStr (34 :: l) = some (str, l.drop n) := by
  unfold ConLeche.Json.parseStringRest at h
  cases hs : ConLeche.Json.strBody l with
  | none => rw [hs] at h; cases h
  | some p =>
    obtain ⟨body, r⟩ := p
    rw [hs] at h
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨s, hu, rfl, hr⟩ := h
    obtain ⟨h1, h2⟩ := strBody_noesc hs hr hb
    rw [unescape_noesc h2] at hu
    simp only [ConLecheX86.Model.Pins.rdStr, show ((34 : UInt8) == 34) = true from rfl, ↓reduceIte, h1 [],
      List.reverse_nil, List.nil_append, hu, Option.map_some, hr]

end ConLecheX86.Prove.Pins.Str
