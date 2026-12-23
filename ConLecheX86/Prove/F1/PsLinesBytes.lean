import ConLecheX86.Prove.F1.PsView
import ConLecheX86.Prove.F1.Canon

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.F1.Lines ConLecheX86.Prove.F1.PsView
open ConLeche.Frontend (ExprRec LineRec lineRecord)

namespace ConLecheX86.Prove.F1.PsLines

/-- The byte offset of line `k` from the cursor: the first `k` lines with their LFs. -/
def off (ls : List (List UInt8)) (k : Nat) : Nat := (enc (ls.take k)).length

/-! ## Offsets -/

@[simp] theorem off_zero (ls : List (List UInt8)) : off ls 0 = 0 := by
  simp [off]

theorem off_succ {ls : List (List UInt8)} {k : Nat} (hk : k < ls.length) :
    off ls (k + 1) = off ls k + ls[k].length + 1 := by
  simp only [off]
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, enc_append]
  simp
  omega

theorem off_full (ls : List (List UInt8)) : off ls ls.length = (enc ls).length := by
  simp [off]

private theorem enc_take_drop (ls : List (List UInt8)) (k : Nat) :
    enc ls = enc (ls.take k) ++ enc (ls.drop k) := by
  rw [← enc_append, List.take_append_drop]

private theorem off_le' (ls : List (List UInt8)) (k : Nat) : off ls k ≤ (enc ls).length := by
  unfold off
  rw [enc_take_drop ls k, List.length_append]
  omega

/-- Line `k` and its LF end at or before the end of the lines. -/
theorem off_lt {ls : List (List UInt8)} {k : Nat} (hk : k < ls.length) :
    off ls k + ls[k].length + 1 ≤ (enc ls).length := by
  rw [← off_succ hk]; exact off_le' ls (k + 1)

theorem off_le {ls : List (List UInt8)} {k : Nat} (hk : k ≤ ls.length) : off ls k ≤ (enc ls).length := by
  exact off_le' ls k

/-- The cursor is at the end exactly after the last line. -/
theorem off_eq_full {ls : List (List UInt8)} {k : Nat} (hk : k ≤ ls.length) (h : off ls k = (enc ls).length) :
    k = ls.length := by
  rcases Nat.lt_or_ge k ls.length with hlt | hge
  · have := off_lt hlt; omega
  · omega

/-- The cursor as a 64-bit address: at the end of the lines iff `k` is the line count (no wrap: the lines and
their margin are below `2^64`). -/
theorem cursor_eq_iff {ls : List (List UInt8)} {L : List (BitVec 8)} (hLA : LinesAt ls L) {k : Nat}
    (hk : k ≤ ls.length) (base : BitVec 64) :
    base + BitVec.ofNat 64 (off ls k) = base + BitVec.ofNat 64 (enc ls).length ↔ k = ls.length := by
  have ⟨_, _, hE, hL⟩ := hLA
  have h1 := off_le (ls := ls) hk
  constructor
  · intro h
    have h2 := (BitVec.add_right_inj base).mp h
    have h3 := congrArg BitVec.toNat h2
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
    exact off_eq_full hk h3
  · rintro rfl; rw [off_full]

/-! ## The bytes of line `k` -/

private theorem bytesU_drop' (L : List (BitVec 8)) (n : Nat) : bytesU (L.drop n) = (bytesU L).drop n := by
  simp [bytesU, List.map_drop]

private theorem bytesU_split {ls : List (List UInt8)} {L : List (BitVec 8)} (hLA : LinesAt ls L) :
    ∃ R, bytesU L = enc ls ++ R :=
  ⟨(bytesU L).drop (enc ls).length, by
    conv => lhs; rw [← List.take_append_drop (enc ls).length (bytesU L)]
    rw [hLA.2.1]⟩

private theorem drop_off_eq {ls : List (List UInt8)} {L : List (BitVec 8)} (hLA : LinesAt ls L) (k : Nat) :
    ∃ R, bytesU (L.drop (off ls k)) = enc (ls.drop k) ++ R := by
  obtain ⟨R, hR⟩ := bytesU_split hLA
  refine ⟨R, ?_⟩
  rw [bytesU_drop', hR, enc_take_drop ls k, List.append_assoc]
  unfold off
  exact List.drop_left

private theorem takeWhile_noLF {l : List UInt8} (h : (10 : UInt8) ∉ l) (r : List UInt8) :
    (l ++ 10 :: r).takeWhile (· != 10) = l := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have hc : c ≠ 10 := fun e => h (by simp [e])
    have hl : (10 : UInt8) ∉ l := fun e => h (by simp [e])
    simp [hc, ih hl]

/-- From the cursor: line `k`, its LF, then the bytes from line `k + 1` on. -/
theorem drop_off {ls : List (List UInt8)} {L : List (BitVec 8)} (hLA : LinesAt ls L) {k : Nat}
    (hk : k < ls.length) :
    (bytesU (L.drop (off ls k))).take (ls[k].length + 1) = ls[k] ++ [10] := by
  obtain ⟨R, hR⟩ := drop_off_eq hLA k
  rw [hR, List.drop_eq_getElem_cons hk, enc_cons,
    show (ls[k] ++ 10 :: enc (ls.drop (k + 1))) ++ R = (ls[k] ++ [10]) ++ (enc (ls.drop (k + 1)) ++ R) by simp]
  exact List.take_left' (by simp)

private theorem lf_getU {ls : List (List UInt8)} {L : List (BitVec 8)} (hLA : LinesAt ls L) {k : Nat}
    (hk : k < ls.length) : (bytesU (L.drop (off ls k)))[ls[k].length]? = some 10 := by
  have h : ((bytesU (L.drop (off ls k))).take (ls[k].length + 1))[ls[k].length]? =
      (ls[k] ++ [10])[ls[k].length]? := by rw [drop_off hLA hk]
  rw [List.getElem?_take_of_lt (by omega)] at h
  rw [h]
  simp

private theorem lf_get {ls : List (List UInt8)} {L : List (BitVec 8)} (hLA : LinesAt ls L) {k : Nat}
    (hk : k < ls.length) : (L.drop (off ls k))[ls[k].length]? = some 0x0A#8 := by
  have h := lf_getU hLA hk
  unfold bytesU at h
  rw [List.getElem?_map] at h
  cases hx : (L.drop (off ls k))[ls[k].length]? with
  | none => rw [hx] at h; cases h
  | some x =>
    rw [hx] at h
    have h' := congrArg UInt8.toBitVec (Option.some.inj h)
    simp at h'
    rw [h']

/-- What con-leche reads as the line at the cursor is line `k`. -/
theorem line_off {ls : List (List UInt8)} {L : List (BitVec 8)} (hLA : LinesAt ls L) {k : Nat}
    (hk : k < ls.length) : line (L.drop (off ls k)) = ls[k] := by
  obtain ⟨R, hR⟩ := drop_off_eq hLA k
  unfold line
  rw [hR, List.drop_eq_getElem_cons hk, enc_cons, List.append_assoc, List.cons_append]
  exact takeWhile_noLF (hLA.1 _ (List.getElem_mem hk)) _

/-- `pg_line`'s line invariant at the cursor (the LF of line `k`, with 64 bytes after it). -/
theorem lineAt_off {ls : List (List UInt8)} {L : List (BitVec 8)} (hLA : LinesAt ls L) {k : Nat}
    (hk : k < ls.length) : LineAt (L.drop (off ls k)) := by
  have hlt := off_lt hk
  have ⟨_, _, hE, hL⟩ := hLA
  refine ⟨⟨ls[k].length, lf_get hLA hk, ?_⟩, ?_⟩
  · simp; omega
  · simp; omega

/-- `pf_nat`'s line invariant inside line `k`, at `j` bytes from its start (`j` at most its length). -/
theorem lineInv_in {ls : List (List UInt8)} {L : List (BitVec 8)} (hLA : LinesAt ls L) {k j : Nat}
    (hk : k < ls.length) (hj : j ≤ ls[k].length) : LineInv (L.drop (off ls k + j)) := by
  have hlt := off_lt hk
  have ⟨_, _, hE, hL⟩ := hLA
  have h := lf_get hLA hk
  rw [List.getElem?_drop] at h
  refine ⟨⟨ls[k].length - j, ?_, ?_⟩, ?_⟩
  · rw [List.getElem?_drop, show off ls k + j + (ls[k].length - j) = off ls k + ls[k].length by omega]
    exact h
  · simp; omega
  · simp; omega

/-- A read of up to 64 bytes from at most `ls[k].length` bytes after the cursor stays inside `L`. -/
theorem in_bytes {ls : List (List UInt8)} {L : List (BitVec 8)} (hLA : LinesAt ls L) {k j n : Nat}
    (hk : k < ls.length) (hj : j ≤ ls[k].length) (hn : n ≤ 64) : off ls k + j + n ≤ L.length := by
  have hlt := off_lt hk
  have ⟨_, _, hE, hL⟩ := hLA
  omega

/-- A prefix without LF read at the cursor lies inside line `k`. -/
theorem prefix_le {ls : List (List UInt8)} {L : List (BitVec 8)} (hLA : LinesAt ls L) {k : Nat}
    (hk : k < ls.length) {P : List UInt8} (hP : 10 ∉ P)
    (h : (bytesU (L.drop (off ls k))).take P.length = P) : P.length ≤ ls[k].length := by
  apply Nat.le_of_not_lt
  intro hlt
  have h2 := lf_getU hLA hk
  have h3 : P[ls[k].length]? = some 10 := by
    rw [← h, List.getElem?_take_of_lt hlt]
    exact h2
  exact hP (List.mem_of_getElem? h3)

/-- A prefix without LF followed by a LF, read at the cursor, is line `k`. -/
theorem canon_line {ls : List (List UInt8)} {L : List (BitVec 8)} (hLA : LinesAt ls L) {k : Nat}
    (hk : k < ls.length) {P : List UInt8} (hP : 10 ∉ P)
    (h : (bytesU (L.drop (off ls k))).take (P.length + 1) = P ++ [10]) : ls[k] = P := by
  rw [← line_off hLA hk]
  unfold line
  rw [← List.take_append_drop (P.length + 1) (bytesU (L.drop (off ls k))), h, List.append_assoc,
    List.singleton_append]
  exact takeWhile_noLF hP _

/-- Windows: the bytes `[j, j + m + n)` are those of `[j, j + m)` then those of `[j + m, j + m + n)`. -/
theorem take_drop_add (L : List (BitVec 8)) (j m n : Nat) :
    bytesU ((L.drop j).take (m + n)) = bytesU ((L.drop j).take m) ++ bytesU ((L.drop (j + m)).take n) := by
  unfold bytesU
  rw [List.take_add, List.map_append, List.drop_drop]

theorem bytesU_take (L : List (BitVec 8)) (n : Nat) : bytesU (L.take n) = (bytesU L).take n := by
  simp [bytesU, List.map_take]

theorem bytesU_drop (L : List (BitVec 8)) (n : Nat) : bytesU (L.drop n) = (bytesU L).drop n := by
  exact bytesU_drop' L n

/-! ## Loads compared with constants -/

private theorem toBytes_wob (w : Width) (xs : List UInt8) (hx : xs.length = w.bytes) :
    Int.toBytes w.bytes (BitVec.ofInt w.bits (Int.ofBytes xs)).toInt = xs := by
  rw [BitVec.toInt_ofInt]
  have e : (2 : Nat) ^ w.bits = 256 ^ w.bytes := by cases w <;> decide
  rw [e]
  exact Int.toBytes_bmod_ofBytes _ xs hx

/-- The bytes of a load that equals the word of the bytes `cs` are `cs` (same width). -/
theorem wob_eq {w : Width} {bs : List (BitVec 8)} {cs : List UInt8} (hb : bs.length = w.bytes)
    (hc : cs.length = w.bytes) (h : wordOfBytes w bs = wordOfBytes w (cs.map UInt8.toBitVec)) :
    bytesU bs = cs := by
  have h1 := toBytes_wob w (bs.map UInt8.ofBitVec) (by simp [hb])
  have h2 := toBytes_wob w ((cs.map UInt8.toBitVec).map UInt8.ofBitVec) (by simp [hc])
  unfold wordOfBytes at h
  rw [h] at h1
  have h3 := h1.symm.trans h2
  unfold bytesU
  rw [h3]
  simp [List.map_map, Function.comp_def]

/-- The low 32 bits of a 64-bit load are the 32-bit load of its first four bytes. -/
theorem wob_low32 {bs : List (BitVec 8)} (hb : bs.length = 8) :
    BitVec.setWidth 32 (wordOfBytes .W64 bs) = wordOfBytes .W32 (bs.take 4) := by
  unfold wordOfBytes
  rw [List.map_take, ← BitVec.ofInt_ofBytes_take 32 4 rfl]
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.ofBytes_ge_zero (bs.map UInt8.ofBitVec))
  rw [hn]
  simp only [Width.bits, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-! ## The lend of the lines, split at an offset -/

theorem lend_split (a : BitVec 64) (L : List (BitVec 8)) {j : Nat} (hj : j ≤ L.length) :
    (a ↦ᵣ L) = (a ↦ᵣ L.take j) ∗ ((a + BitVec.ofNat 64 j) ↦ᵣ L.drop j) := by
  conv => lhs; rw [← List.take_append_drop j L]
  rw [pointsToBytesRO_append, List.length_take, Nat.min_eq_left hj]

/-! ## A number read by `pf_nat` -/

/-- The bytes `pf_nat` consumed for a number `v` (its `NatRes`) are a JSON number text of `v`. -/
theorem nat_text {L : List (BitVec 8)} {n v : Nat} (hn : n ≤ L.length) (hno : 0x0A#8 ∉ L.take n)
    (hp : ConLeche.Json.parseNumber (line L) = some ((v : Int), (line L).drop n)) :
    ConLeche.Json.NumberText (bytesU (L.take n)) (v : Int) := by
  obtain ⟨s, hs, hT, _⟩ := ConLeche.Json.parseNumber_sound hp
  have hne : ∀ j (hj : j < n), L[j]'(by omega) ≠ 0x0A#8 := by
    intro j hj he
    apply hno
    have e : (L.take n)[j]'(by simp; omega) = L[j] := List.getElem_take
    rw [← he, ← e]
    exact List.getElem_mem _
  have hline := line_drop hn hne
  have hlen : (bytesU (L.take n)).length = n := by rw [bytesU_length, List.length_take]; omega
  have htake : (line L).take n = bytesU (L.take n) := by
    rw [hline, List.take_left' hlen]
  have hs' : (line L).take n = s := List.append_cancel_right ((List.take_append_drop n (line L)).trans hs)
  rw [← htake, hs']
  exact hT

/-! ## The model, one line on -/

end ConLecheX86.Prove.F1.PsLines
