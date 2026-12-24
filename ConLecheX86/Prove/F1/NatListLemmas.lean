-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLeche.Verify.Scan.Proof.JsonParseCorrect
import ConLecheX86.Prove.F1.Line

open Kraken.X64

namespace ConLecheX86.Prove.F1.NatList

open ConLecheX86.Prove.F1
open ConLeche ConLeche.Json

/-- A JSON number of a NAT. -/
def numJ (v : Nat) : Json := .num (v : Int)

/-- No LF among the first `k` bytes: `line` from `k` on is the line's drop. -/
theorem line_drop_eq {L : List (BitVec 8)} {k : Nat} (hk : k ≤ L.length) (h : 0x0A#8 ∉ L.take k) :
    (line L).drop k = line (L.drop k) := by
  have hne : ∀ j (hj : j < k), L[j]'(by omega) ≠ 0x0A#8 := by
    intro j hj he
    apply h
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp; omega, by simp [List.getElem_take, he]⟩
  have : (bytesU (L.take k)).length = k := by rw [bytesU_length, List.length_take]; omega
  rw [line_drop hk hne]
  exact List.drop_left' this

/-- No LF among `a + b` bytes from two runs. -/
theorem nolf_add {L : List (BitVec 8)} {a b : Nat} (ha : 0x0A#8 ∉ L.take a)
    (hb : 0x0A#8 ∉ (L.drop a).take b) : 0x0A#8 ∉ L.take (a + b) := by
  rw [List.take_add, List.mem_append]
  rintro (h | h)
  · exact ha h
  · exact hb h

/-- One more byte that is not a LF. -/
theorem nolf_succ {L : List (BitVec 8)} {a : Nat} (ha : 0x0A#8 ∉ L.take a) (h : a < L.length)
    (hne : L[a] ≠ 0x0A#8) : 0x0A#8 ∉ L.take (a + 1) := by
  rw [List.take_add_one, List.mem_append]
  rintro (h' | h')
  · exact ha h'
  · rw [List.getElem?_eq_getElem h] at h'
    simp at h'
    exact hne h'.symm

/-- `drop` of `drop`. -/
theorem drop_drop' (L : List (BitVec 8)) (a b : Nat) : (L.drop a).drop b = L.drop (a + b) := by
  rw [List.drop_drop]

/-- The first byte of a number is `-` or a digit. -/
theorem numberText_head {s : List UInt8} {n : Int} (h : NumberText s n) :
    ∃ c r, s = c :: r ∧ (c = 0x2D ∨ (0x30 ≤ c ∧ c ≤ 0x39)) := by
  cases h with
  | nonneg hi =>
    cases hi with
    | zero => exact ⟨_, _, rfl, Or.inr (by decide)⟩
    | digits h1 h2 _ =>
      refine ⟨_, _, rfl, Or.inr ⟨?_, h2⟩⟩
      exact UInt8.le_trans (by decide) h1
  | neg _ => exact ⟨_, _, rfl, Or.inl rfl⟩

/-- A number read by `parseNumber` is the value `parseValue` reads, and it consumes at least one byte. -/
theorem parseValue_of_number {l r : List UInt8} {n : Int} (h : parseNumber l = some (n, r)) :
    parseValue l = some (.num n, r) ∧ r.length < l.length := by
  obtain ⟨s, hl, hs, -⟩ := parseNumber_sound h
  obtain ⟨c, s', rfl, hc⟩ := numberText_head hs
  subst hl
  refine ⟨?_, by simp; omega⟩
  have h1 : (c == 0x22) = false := by
    rw [beq_eq_false_iff_ne]; intro he; subst he; revert hc; decide
  have h2 : (c == 0x5B) = false := by
    rw [beq_eq_false_iff_ne]; intro he; subst he; revert hc; decide
  have h3 : (c == 0x7B) = false := by
    rw [beq_eq_false_iff_ne]; intro he; subst he; revert hc; decide
  have h4 : (c == 0x6E) = false := by
    rw [beq_eq_false_iff_ne]; intro he; subst he; revert hc; decide
  have h5 : (c == 0x74) = false := by
    rw [beq_eq_false_iff_ne]; intro he; subst he; revert hc; decide
  have h6 : (c == 0x66) = false := by
    rw [beq_eq_false_iff_ne]; intro he; subst he; revert hc; decide
  rw [List.cons_append, parseValue.eq_def]
  simp only [h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte]
  rw [← List.cons_append, h]
  rfl

/-- An array's value. -/
theorem parseValue_arr (r : List UInt8) :
    parseValue (0x5B :: r) = (parseArrayRest r).map fun (xs, r) => (.arr xs, r) := by
  rw [parseValue.eq_def]
  simp

def Cont (L : List (BitVec 8)) (xs : List Nat) (c : Nat) : Prop :=
  ∀ js rest, parseElements (line (L.drop c)) = some (js, rest) →
    parseValue (line L) = some (.arr (xs.map numJ ++ js), rest)

/-- The opening bracket and the whitespace after it, when no `]` follows: the loop's start. -/
theorem cont_open {L : List (BitVec 8)} {c : Nat} (h0 : line L = 0x5B :: line (L.drop 1))
    (hws : skipWs (line (L.drop 1)) = line (L.drop c))
    (hno : ∀ r, line (L.drop c) ≠ 0x5D :: r) : Cont L [] c := by
  intro js rest h
  rw [h0, parseValue_arr, parseArrayRest_open (by rw [hws]; exact hno), hws, h]
  rfl

/-- `[` then whitespace then `]`: the empty array. -/
theorem value_empty {L : List (BitVec 8)} {c : Nat} (h0 : line L = 0x5B :: line (L.drop 1))
    (hws : skipWs (line (L.drop 1)) = line (L.drop c))
    (hcl : line (L.drop c) = 0x5D :: line (L.drop (c + 1))) :
    parseValue (line L) = some (.arr (([] : List Nat).map numJ), line (L.drop (c + 1))) := by
  rw [h0, parseValue_arr, parseArrayRest_close (by rw [hws]; exact hcl)]
  rfl

/-- One element `v`, whitespace, a comma, whitespace: the loop's back edge. -/
theorem cont_step {L : List (BitVec 8)} {xs : List Nat} {c c1 c2 c3 : Nat} {v : Nat}
    (hcont : Cont L xs c)
    (hnum : parseNumber (line (L.drop c)) = some ((v : Int), line (L.drop c1)))
    (hws1 : skipWs (line (L.drop c1)) = line (L.drop c2))
    (hcomma : line (L.drop c2) = 0x2C :: line (L.drop (c2 + 1)))
    (hws2 : skipWs (line (L.drop (c2 + 1))) = line (L.drop c3)) :
    Cont L (xs ++ [v]) c3 := by
  intro js rest h
  obtain ⟨hv, hlt⟩ := parseValue_of_number hnum
  have he : parseElements (line (L.drop c)) = some (numJ v :: js, rest) := by
    rw [parseElements_eq, hv]
    simp only [hlt, ↓reduceIte]
    rw [parseAfterElement_comma (by rw [hws1]; exact hcomma), hws2, h]
    rfl
  rw [hcont _ _ he]
  simp [List.map_append, numJ]

/-- One element `v`, whitespace, `]`: the array's end. -/
theorem value_end {L : List (BitVec 8)} {xs : List Nat} {c c1 c2 : Nat} {v : Nat}
    (hcont : Cont L xs c)
    (hnum : parseNumber (line (L.drop c)) = some ((v : Int), line (L.drop c1)))
    (hws1 : skipWs (line (L.drop c1)) = line (L.drop c2))
    (hcl : line (L.drop c2) = 0x5D :: line (L.drop (c2 + 1))) :
    parseValue (line L) = some (.arr ((xs ++ [v]).map numJ), line (L.drop (c2 + 1))) := by
  obtain ⟨hv, hlt⟩ := parseValue_of_number hnum
  have he : parseElements (line (L.drop c)) = some ([numJ v], line (L.drop (c2 + 1))) := by
    rw [parseElements_eq, hv]
    simp only [hlt, ↓reduceIte]
    rw [parseAfterElement_close (by rw [hws1]; exact hcl)]
    rfl
  rw [hcont _ _ he]
  simp [List.map_append]

end ConLecheX86.Prove.F1.NatList
