import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Heap.Window
import X86WP.Rules.FlagsMore
import ConLeche.Verify.Scan.Proof.JsonParse

open Kraken.X64

open X86WP.Heap X86WP.Mech

namespace ConLecheX86.Prove.F1

/-- The line invariant at the cursor: the bytes `L` from the cursor on hold a LF, and 7 bytes after it; and `L`
fits the address space (a read-only lend may hold the same byte twice, so the heap formula alone does not bound
`L`; a caller's `L` is the rest of a buffer, shorter than `2^64`). -/
def LineInv (L : List (BitVec 8)) : Prop := (∃ e, L[e]? = some 0x0A#8 ∧ e + 8 ≤ L.length) ∧ L.length < 2 ^ 64

/-- The ghost values of a call: the cursor and the bytes from it on. -/
structure LineArgs where
  p : BitVec 64
  L : List (BitVec 8)

/-- The bytes, as con-leche's grammar reads them. -/
def bytesU (L : List (BitVec 8)) : List UInt8 := L.map UInt8.ofBitVec

/-- The line from the cursor on, without its line feed (con-leche's `lineRest` at the cursor). -/
def line (L : List (BitVec 8)) : List UInt8 := (bytesU L).takeWhile (· != 10)

/-! ## Bytes of a loaded word -/

theorem wob8_toNat (a : BitVec 8) : (wordOfBytes .W8 [a]).toNat = a.toNat := by
  unfold wordOfBytes Int.ofBytes
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Width.bits]
  rw [BitVec.toNat_ofInt]
  have ha := a.isLt
  simp only [UInt8.toNat_ofBitVec, Int.zero_mul, Int.zero_add]
  omega

/-- A load of width `w` at `off` inside read-only bytes, at an address written as the rule computes it. -/
theorem rd_at {Q F : SepProp} {a : BitVec 64} {L : List (BitVec 8)} (off : Nat) (w : Width)
    (h : Q ⊢ (a ↦ᵣ L) ∗ F) (hoff : off + w.bytes ≤ L.length) {addr : BitVec 64}
    (haddr : addr = a + BitVec.ofNat 64 off) :
    X86WP.MemRd (SepProp.Satisfies Q) addr w (wordOfBytes w ((L.drop off).take w.bytes)) :=
  haddr ▸ MemRd.of_bytesRO_at h hoff

/-- The byte loaded at `off`. -/
theorem take1_of_lt {L : List (BitVec 8)} {off : Nat} (h : off < L.length) :
    (L.drop off).take 1 = [L[off]] := by
  rw [List.drop_eq_getElem_cons h, List.take_succ_cons, List.take_zero]

theorem wob8_at {L : List (BitVec 8)} {off : Nat} (h : off < L.length) :
    (wordOfBytes .W8 ((L.drop off).take 1)).toNat = L[off].toNat := by
  rw [take1_of_lt h, wob8_toNat]

/-- The byte loaded at `off` by `movzbl`, as the 32-bit and the 64-bit register see it. -/
theorem byte32_toNat {L : List (BitVec 8)} {off : Nat} (h : off < L.length) :
    (BitVec.setWidth 32 (wordOfBytes .W8 ((L.drop off).take 1))).toNat = L[off].toNat := by
  rw [BitVec.toNat_setWidth, wob8_at h]
  have := L[off].isLt
  omega

theorem byte64_toNat {L : List (BitVec 8)} {off : Nat} (h : off < L.length) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (wordOfBytes .W8 ((L.drop off).take 1)))).toNat = L[off].toNat := by
  rw [BitVec.toNat_setWidth, byte32_toNat h]
  have := L[off].isLt
  omega

/-- A byte compared with a 32-bit constant below 256. -/
theorem byte_eq_of {L : List (BitVec 8)} {off n : Nat} (h : off < L.length) (hn : n < 256)
    (he : BitVec.setWidth 32 (wordOfBytes .W8 ((L.drop off).take 1)) = BitVec.ofNat 32 n) :
    L[off] = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat he
  rw [byte32_toNat h, BitVec.toNat_ofNat] at this
  rw [this, BitVec.toNat_ofNat]
  omega

theorem byte_ne_of {L : List (BitVec 8)} {off n : Nat} (h : off < L.length) (hn : n < 256)
    (he : (BitVec.setWidth 32 (wordOfBytes .W8 ((L.drop off).take 1)) == BitVec.ofNat 32 n) = false) :
    L[off] ≠ BitVec.ofNat 8 n := by
  intro hc
  have : BitVec.setWidth 32 (wordOfBytes .W8 ((L.drop off).take 1)) = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq
    rw [byte32_toNat h, hc, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  simp [this] at he

/-- `p + k - p` is `k`, for `k` below `2^64`. -/
theorem off_toNat {p : BitVec 64} {k : Nat} (hk : k < 2 ^ 64) : (p + BitVec.ofNat 64 k - p).toNat = k := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega

/-- The LF of the line invariant bounds a run of non-LF bytes. -/
theorem lt_lf {L : List (BitVec 8)} {e i : Nat} (he : L[e]? = some 0x0A#8) (hi : i < L.length)
    (hne : ∀ j (hj : j ≤ i), L[j]'(by omega) ≠ 0x0A#8) : i < e := by
  have hel : e < L.length := by
    rcases Nat.lt_or_ge e L.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at he; cases he
  rcases Nat.lt_or_ge i e with h | h
  · exact h
  · exfalso
    apply hne e h
    rw [List.getElem?_eq_getElem hel] at he
    exact Option.some.inj he

/-! ## The line -/

theorem bytesU_length (L : List (BitVec 8)) : (bytesU L).length = L.length := by simp [bytesU]

theorem bytesU_getElem {L : List (BitVec 8)} {i : Nat} (h : i < L.length) :
    (bytesU L)[i]'(by rw [bytesU_length]; exact h) = UInt8.ofBitVec L[i] := by simp [bytesU]

theorem ofBitVec_toNat (a : BitVec 8) : (UInt8.ofBitVec a).toNat = a.toNat := rfl

/-- `line` of a list that starts with `k` non-LF bytes is those bytes followed by `line` of the rest. -/
theorem line_drop {L : List (BitVec 8)} {k : Nat} (hk : k ≤ L.length)
    (h : ∀ j (hj : j < k), L[j]'(by omega) ≠ 0x0A#8) :
    line L = bytesU (L.take k) ++ line (L.drop k) := by
  induction k generalizing L with
  | zero => simp [line, bytesU]
  | succ k ih =>
    match L, hk with
    | a :: L', hk =>
      have ha : a ≠ 0x0A#8 := h 0 (by omega)
      have ih' := ih (L := L') (by simp at hk; omega) (fun j hj => h (j + 1) (by omega))
      have hne : (UInt8.ofBitVec a != 10) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro he; apply ha
        have := congrArg UInt8.toBitVec he
        simpa using this
      simp only [line, bytesU, List.map_cons, List.takeWhile_cons, hne, ↓reduceIte,
        List.take_succ_cons, List.drop_succ_cons, List.cons_append] at ih' ⊢
      rw [ih']

/-- The line ends at the first LF: if `L[k]` is a LF, the line from `k` on is empty. -/
theorem line_of_lf {L : List (BitVec 8)} {k : Nat} (hk : k < L.length) (h : L[k] = 0x0A#8) :
    line (L.drop k) = [] := by
  rw [List.drop_eq_getElem_cons hk, h]
  simp [line, bytesU]

/-- If `L[k]` is not a LF, the line from `k` on starts with it. -/
theorem line_of_ne {L : List (BitVec 8)} {k : Nat} (hk : k < L.length) (h : L[k] ≠ 0x0A#8) :
    line (L.drop k) = UInt8.ofBitVec L[k] :: line (L.drop (k + 1)) := by
  rw [List.drop_eq_getElem_cons hk]
  have hne : (UInt8.ofBitVec L[k] != 10) = true := by
    simp only [bne_iff_ne, ne_eq]
    intro he; apply h
    have := congrArg UInt8.toBitVec he
    simpa using this
  simp only [line, bytesU, List.map_cons, List.takeWhile_cons, hne, ↓reduceIte]

end ConLecheX86.Prove.F1
