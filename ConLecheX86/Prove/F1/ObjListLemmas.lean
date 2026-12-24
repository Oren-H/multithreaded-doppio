-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.Prove.F1.NatListLemmas
import X86WP.Heap.Narrow

open Kraken.X64

namespace ConLecheX86.Prove.F1.ObjList

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.NatList
open ConLeche ConLeche.Json
open X86WP.Heap

/-! ## Line helpers -/

/-- The line's bytes from `c` on, split off as the callee's. -/
theorem ro_split (p : BitVec 64) (L : List (BitVec 8)) {c : Nat} (hc : c ≤ L.length) :
    (p ↦ᵣ L) = (p ↦ᵣ L.take c) ∗ ((p + BitVec.ofNat 64 c) ↦ᵣ L.drop c) := by
  conv => lhs; rw [← List.take_append_drop c L]
  rw [pointsToBytesRO_append, List.length_take, Nat.min_eq_left hc]

/-- The line invariant from the cursor `c` on, when no LF comes before it. -/
theorem lineInv_drop {L : List (BitVec 8)} {c : Nat} (h : LineInv L) (hno : 0x0A#8 ∉ L.take c) :
    LineInv (L.drop c) := by
  obtain ⟨⟨e, he, hlen⟩, h64⟩ := h
  have hce : c ≤ e := by
    rcases Nat.lt_or_ge e c with h' | h'
    · exfalso; apply hno
      rw [List.mem_iff_getElem?]
      exact ⟨e, by rw [List.getElem?_take, ite_eq_left_iff.mpr (fun h => absurd h' h), he]⟩
    · exact h'
  refine ⟨⟨e - c, ?_, by simp; omega⟩, by simp; omega⟩
  rw [List.getElem?_drop, show c + (e - c) = e by omega, he]

theorem nolf_one {L : List (BitVec 8)} (h : 1 ≤ L.length) (hb : L.getD 0 0#8 ≠ 0x0A#8) :
    0x0A#8 ∉ L.take 1 := by
  obtain ⟨a, L', rfl⟩ : ∃ a L', L = a :: L' := by
    cases L with
    | nil => simp at h
    | cons a L' => exact ⟨a, L', rfl⟩
  simp only [List.take_succ_cons, List.take_zero, List.mem_singleton]
  intro he; apply hb; simp [he]

theorem getD_drop {L : List (BitVec 8)} {c j : Nat} (h : c + j < L.length) :
    (L.drop c).getD j 0#8 = L[c + j] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_eq_getElem h, Option.getD_some]

theorem getD_zero {L : List (BitVec 8)} (h : 0 < L.length) : L.getD 0 0#8 = L[0] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem line_cons_of {L : List (BitVec 8)} {k : Nat} {b : BitVec 8} (hk : k < L.length) (hb : L[k] = b)
    (hne : b ≠ 0x0A#8) : line (L.drop k) = UInt8.ofBitVec b :: line (L.drop (k + 1)) := by
  rw [line_of_ne hk (by rw [hb]; exact hne), hb]

theorem line_ne_cons {L : List (BitVec 8)} {k : Nat} {b c : BitVec 8} (hk : k < L.length) (hb : L[k] = b)
    (hne : b ≠ c) : ∀ r, line (L.drop k) ≠ UInt8.ofBitVec c :: r := by
  intro r h
  by_cases hlf : b = 0x0A#8
  · rw [line_of_lf hk (hb.trans hlf)] at h; cases h
  · rw [line_cons_of hk hb hlf] at h
    injection h with h1
    exact hne (by simpa using congrArg UInt8.toBitVec h1)

/-- The line opens with `[`. -/
theorem line_open {L : List (BitVec 8)} (h : 0 < L.length) (hb : L.getD 0 0#8 = 91#8) :
    line L = 0x5B :: line (L.drop 1) := by
  have := line_cons_of (k := 0) (b := 91#8) h (by rw [← getD_zero h]; exact hb) (by decide)
  rw [List.drop_zero] at this; exact this

/-! ## The array reader, one element at a time -/

/-- A value read by `parseValue` consumes at least one byte. -/
theorem parseValue_shorter {l r : List UInt8} {v : Json} (h : parseValue l = some (v, r)) :
    r.length < l.length := by
  obtain ⟨s, hl, hs⟩ := parseValue_sound h
  have := hs.length_pos
  rw [hl, List.length_append]; omega

def ContJ (L : List (BitVec 8)) (vs : List Json) (c : Nat) : Prop :=
  ∀ ws rest, parseElements (line (L.drop c)) = some (ws, rest) →
    parseValue (line L) = some (.arr (vs ++ ws), rest)

/-- The opening bracket and the whitespace after it, when no `]` follows: the loop's start. -/
theorem contJ_open {L : List (BitVec 8)} {c : Nat} (h0 : line L = 0x5B :: line (L.drop 1))
    (hws : skipWs (line (L.drop 1)) = line (L.drop c))
    (hno : ∀ r, line (L.drop c) ≠ 0x5D :: r) : ContJ L [] c := by
  intro ws rest h
  rw [h0, parseValue_arr, parseArrayRest_open (by rw [hws]; exact hno), hws, h]
  rfl

/-- `[` then whitespace then `]`: the empty array. -/
theorem valueJ_empty {L : List (BitVec 8)} {c : Nat} (h0 : line L = 0x5B :: line (L.drop 1))
    (hws : skipWs (line (L.drop 1)) = line (L.drop c))
    (hcl : line (L.drop c) = 0x5D :: line (L.drop (c + 1))) :
    parseValue (line L) = some (.arr [], line (L.drop (c + 1))) := by
  rw [h0, parseValue_arr, parseArrayRest_close (by rw [hws]; exact hcl)]
  rfl

/-- One element `v`, whitespace, a comma, whitespace: the loop's back edge. -/
theorem contJ_step {L : List (BitVec 8)} {vs : List Json} {c c1 c2 c3 : Nat} {v : Json}
    (hcont : ContJ L vs c)
    (hv : parseValue (line (L.drop c)) = some (v, line (L.drop c1)))
    (hws1 : skipWs (line (L.drop c1)) = line (L.drop c2))
    (hcomma : line (L.drop c2) = 0x2C :: line (L.drop (c2 + 1)))
    (hws2 : skipWs (line (L.drop (c2 + 1))) = line (L.drop c3)) :
    ContJ L (vs ++ [v]) c3 := by
  intro ws rest h
  have hlt := parseValue_shorter hv
  have he : parseElements (line (L.drop c)) = some (v :: ws, rest) := by
    rw [parseElements_eq, hv]
    simp only [hlt, ↓reduceIte]
    rw [parseAfterElement_comma (by rw [hws1]; exact hcomma), hws2, h]
    rfl
  rw [hcont _ _ he]
  simp

/-- One element `v`, whitespace, `]`: the array's end. -/
theorem valueJ_end {L : List (BitVec 8)} {vs : List Json} {c c1 c2 : Nat} {v : Json}
    (hcont : ContJ L vs c)
    (hv : parseValue (line (L.drop c)) = some (v, line (L.drop c1)))
    (hws1 : skipWs (line (L.drop c1)) = line (L.drop c2))
    (hcl : line (L.drop c2) = 0x5D :: line (L.drop (c2 + 1))) :
    parseValue (line L) = some (.arr (vs ++ [v]), line (L.drop (c2 + 1))) := by
  have hlt := parseValue_shorter hv
  have he : parseElements (line (L.drop c)) = some ([v], line (L.drop (c2 + 1))) := by
    rw [parseElements_eq, hv]
    simp only [hlt, ↓reduceIte]
    rw [parseAfterElement_close (by rw [hws1]; exact hcl)]
    rfl
  rw [hcont _ _ he]

/-- The decoded list grows by one decoded element. -/
theorem mapM_snoc {α β ε : Type} {f : α → Except ε β} {xs : List α} {ys : List β} {x : α} {y : β}
    (h1 : xs.mapM f = .ok ys) (h2 : f x = .ok y) : (xs ++ [x]).mapM f = .ok (ys ++ [y]) := by
  rw [List.mapM_append, h1]
  simp only [List.mapM_cons, List.mapM_nil, h2]
  rfl

end ConLecheX86.Prove.F1.ObjList
