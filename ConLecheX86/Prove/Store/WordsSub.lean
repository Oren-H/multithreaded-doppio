import ConLecheX86.Prove.Store.WordsAt
import X86WP.Heap.Words

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.Prove.Store

private theorem addr_at {a ea : BitVec 64} {off : Nat} (hk : (ea - a).toNat = off) :
    ea = a + BitVec.ofNat 64 (8 * (off / 8)) + BitVec.ofNat 64 (off % 8) := by
  rw [X86WP.eq_add_of_toNat hk, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega

private theorem addr_w {a ea : BitVec 64} {off : Nat} (hk : (ea - a).toNat = off) (hal : off % 8 = 0) :
    ea = a + BitVec.ofNat 64 (8 * (off / 8)) := by
  rw [X86WP.eq_add_of_toNat hk]; congr 2; omega

private theorem addr_w4 {a ea : BitVec 64} {off : Nat} (hk : (ea - a).toNat = off) (hal : off % 8 = 4) :
    ea = a + BitVec.ofNat 64 (8 * (off / 8)) + 4#64 := by
  rw [X86WP.eq_add_of_toNat hk, BitVec.add_assoc]
  change _ = a + (BitVec.ofNat 64 (8 * (off / 8)) + BitVec.ofNat 64 4)
  rw [BitVec.ofNat_add_ofNat]; congr 2; omega

/-- A narrow load at a byte offset (not 0) inside a word of a word list. -/
@[xside] theorem MemRd.of_words64_in_at {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {off : Nat}
    {w : Width} (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hk : (ea - a).toNat = off) (_hnz : off % 8 ≠ 0)
    (hw : off % 8 + w.bytes ≤ 8) (hoff : off / 8 < ws.length) :
    X86WP.MemRd (Satisfies P) ea w (((ws.getD (off / 8) 0#64) >>> (8 * (off % 8))).setWidth w.bits) := by
  rw [addr_at hk]
  rw [words_cell a ws _ hoff, sepConj_assoc] at h
  rw [← wordOfBytes_bytesW64 _ _ _ hw]
  exact MemRd.of_pts64_at h hw

/-- A 32-bit store at the start of a word of a word list: the low half is replaced. -/
@[xside] theorem MemWr.of_words64_in_lo32 {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {off : Nat}
    {v : BitVec 32} (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 8 = 0)
    (hoff : off / 8 < ws.length) :
    X86WP.MemWr (Satisfies P) ea .W32 v
      (Satisfies ((a ↦₆₄* ws.set (off / 8) ((ws.getD (off / 8) 0#64).extractLsb' 32 32 ++ v)) ∗ F)) := by
  rw [addr_w hk hal]
  rw [words_cell a ws _ hoff, pointsTo64_halves, sepConj_assoc, sepConj_assoc] at h
  refine MemWr.weaken (MemWr.of_pts32 (v := v) h) ?_
  intro m hm
  rw [← words_cell_set a ws _ hoff, pointsTo64_halves, BitVec.extractLsb'_append_eq_right,
    BitVec.extractLsb'_append_eq_left, sepConj_assoc, sepConj_assoc]
  exact hm

/-- A 32-bit store at byte 4 of a word of a word list: the high half is replaced. -/
@[xside] theorem MemWr.of_words64_in_hi32 {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {off : Nat}
    {v : BitVec 32} (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 8 = 4)
    (hoff : off / 8 < ws.length) :
    X86WP.MemWr (Satisfies P) ea .W32 v
      (Satisfies ((a ↦₆₄* ws.set (off / 8) (v ++ (ws.getD (off / 8) 0#64).extractLsb' 0 32)) ∗ F)) := by
  rw [addr_w4 hk hal]
  rw [words_cell a ws _ hoff, pointsTo64_halves, sepConj_assoc, sepConj_assoc, sepConj_left_comm] at h
  refine MemWr.weaken (MemWr.of_pts32 (v := v) h) ?_
  intro m hm
  rw [← words_cell_set a ws _ hoff, pointsTo64_halves, BitVec.extractLsb'_append_eq_right,
    BitVec.extractLsb'_append_eq_left, sepConj_assoc, sepConj_assoc, sepConj_left_comm]
  exact hm

/-! ## The halves after the stores -/

theorem lo32_hi_append (x : BitVec 32) (y : BitVec 32) : (x ++ y).setWidth 32 = y :=
  BitVec.setWidth_append_eq_right

theorem hi32_hi_append (x : BitVec 32) (y : BitVec 32) : ((x ++ y) >>> 32).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_append_eq_mul_add,
    Nat.shiftRight_eq_div_pow]
  have hx := x.isLt; have hy := y.isLt
  omega

end ConLecheX86.Prove.Store
