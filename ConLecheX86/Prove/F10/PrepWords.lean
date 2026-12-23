import ConLecheX86.Prove.Store.WordsAt
import X86WP.Heap.Words

open Kraken.X64

open X86WP.Heap SepProp

namespace ConLecheX86.Prove.Store

theorem extract_lo_append (x y : BitVec 32) : (x ++ y).extractLsb' 0 32 = y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_append, Nat.shiftRight_zero]
  have hy := y.isLt
  rw [Nat.shiftLeft_eq, Nat.or_mod_two_pow, Nat.mul_mod_left, Nat.zero_or, Nat.mod_eq_of_lt hy]

theorem extract_hi_append (x y : BitVec 32) : (x ++ y).extractLsb' 32 32 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_append]
  have hx := x.isLt
  have hy := y.isLt
  rw [← Nat.shiftLeft_add_eq_or_of_lt hy, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hy, Nat.zero_add,
    Nat.mod_eq_of_lt hx]

/-- Two cells `j`, `j + 1` of a u32 list, and the rest. -/
theorem words32_two (a : BitVec 64) (vs : List (BitVec 32)) (j : Nat) (hj : j + 1 < vs.length) :
    (a ↦₃₂* vs) = ((a + BitVec.ofNat 64 (4 * j)) ↦₃₂ vs.getD j 0#32) ∗
      (((a + BitVec.ofNat 64 (4 * j) + 4#64) ↦₃₂ vs.getD (j + 1) 0#32) ∗
        ((a ↦₃₂* vs.take j) ∗ ((a + BitVec.ofNat 64 (4 * j) + 4#64 + 4#64) ↦₃₂* vs.drop (j + 2)))) := by
  rw [words32_cell a vs j (by omega)]
  have hd : (vs.drop (j + 1)).length > 0 := by rw [List.length_drop]; omega
  obtain ⟨u, us, hu⟩ : ∃ u us, vs.drop (j + 1) = u :: us := by
    cases h : vs.drop (j + 1) with
    | nil => rw [h] at hd; simp at hd
    | cons u us => exact ⟨u, us, rfl⟩
  have hu1 : vs.getD (j + 1) 0#32 = u := by
    have h0 : (vs.drop (j + 1))[0]? = some u := by rw [hu]; rfl
    rw [List.getElem?_drop, Nat.add_zero] at h0
    rw [List.getD_eq_getElem?_getD, h0]; rfl
  have hu2 : vs.drop (j + 2) = us := by
    rw [show j + 2 = (j + 1) + 1 by omega, ← List.drop_drop, hu]; rfl
  rw [hu, pointsToWords32_cons, hu1, hu2]
  congr 1
  rw [sepConj_left_comm]

/-- Two adjacent u32 cells are one 64-bit cell (low half first). -/
theorem cells32_pair (a : BitVec 64) (x y : BitVec 32) :
    ((a ↦₃₂ x) ∗ ((a + 4#64) ↦₃₂ y)) = (a ↦₆₄ (y ++ x)) := by
  rw [pointsTo64_halves, extract_lo_append, extract_hi_append]

private theorem addr_idx4' {a ea : BitVec 64} {off : Nat} (hk : (ea - a).toNat = off) (hal : off % 4 = 0) :
    ea = a + BitVec.ofNat 64 (4 * (off / 4)) := by
  rw [X86WP.eq_add_of_toNat hk]; congr 2; omega

/-- A 64-bit store at cell `j` of a list of 32-bit cells: cell `j` gets the low half, cell `j + 1` the high. -/
@[xside] theorem MemWr.of_words32_in_64 {P F : SepProp} {a ea : BitVec 64} {vs : List (BitVec 32)} {off : Nat}
    {v : BitVec 64} (h : P ⊢ (a ↦₃₂* vs) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 4 = 0)
    (hoff : off / 4 + 1 < vs.length) :
    X86WP.MemWr (Satisfies P) ea .W64 v
      (Satisfies ((a ↦₃₂* ((vs.set (off / 4) (v.extractLsb' 0 32)).set (off / 4 + 1) (v.extractLsb' 32 32))) ∗
        F)) := by
  rw [addr_idx4' hk hal]
  generalize off / 4 = j at hoff ⊢
  rw [words32_two a vs j hoff, ← sepConj_assoc, cells32_pair, sepConj_assoc] at h
  refine MemWr.weaken (MemWr.of_pts64 (v := v) h) ?_
  intro m hm
  have hl : j + 1 < ((vs.set j (v.extractLsb' 0 32)).set (j + 1) (v.extractLsb' 32 32)).length := by
    simp only [List.length_set]; exact hoff
  rw [words32_two a _ j hl]
  have e0 : ((vs.set j (v.extractLsb' 0 32)).set (j + 1) (v.extractLsb' 32 32)).getD j 0#32 = v.extractLsb' 0 32 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]; rfl
  have e1 : ((vs.set j (v.extractLsb' 0 32)).set (j + 1) (v.extractLsb' 32 32)).getD (j + 1) 0#32 =
      v.extractLsb' 32 32 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp only [List.length_set]; omega)]; rfl
  have e2 : ((vs.set j (v.extractLsb' 0 32)).set (j + 1) (v.extractLsb' 32 32)).take j = vs.take j := by
    rw [List.take_set_of_le (by omega), List.take_set_of_le (by omega)]
  have e3 : ((vs.set j (v.extractLsb' 0 32)).set (j + 1) (v.extractLsb' 32 32)).drop (j + 2) = vs.drop (j + 2) := by
    rw [List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega)]
  rw [e0, e1, e2, e3, ← sepConj_assoc, ← pointsTo64_halves, sepConj_assoc]
  exact hm

end ConLecheX86.Prove.Store
