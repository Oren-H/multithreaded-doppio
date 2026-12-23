import ConLecheX86.Hand.Kept.ImView
import ConLecheX86.Pilot.WordArrays

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.Hand.KeptTblArea

open ConLecheX86.F2.Prove.Kept.MemoTable

/-- At its place the first table has at least one word. -/
theorem geom_len_pos {m : TblImg} (hg : TblGeom m) : 1 ≤ m.ws.length := by
  obtain ⟨-, -, -, -, -, -, hl2, -, ⟨n, hn, hn8⟩, -⟩ := hg
  omega

/-- **The second table's base is the first's end**, as a word. -/
theorem geom_base2_eq {m : TblImg} (hg : TblGeom m) :
    m.base2 = m.base + BitVec.ofNat 64 (8 * m.ws.length) := by
  have h1 := geom_len_pos hg
  obtain ⟨-, -, -, -, -, hb2, hl2, hfit, -, -⟩ := hg
  apply BitVec.eq_of_toNat_eq
  rw [hb2, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := m.base.isLt
  rw [Nat.mod_eq_of_lt (show 8 * m.ws.length < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]

/-- **The two tables' words are the one area's words.** -/
theorem tblArea_join {m : TblImg} (hg : TblGeom m) :
    ((m.base ↦₆₄* m.ws) ∗ (m.base2 ↦₆₄* m.ws2)) = (m.base ↦₆₄* (m.ws ++ m.ws2)) := by
  rw [ConLecheX86.WordArrays.pointsToWords64_append, ← geom_base2_eq hg]

/-- **The same, zeroed**: both tables zero are the area zero, at the area's length. -/
theorem tblArea_join_zero {m : TblImg} (hg : TblGeom m) :
    ((m.base ↦₆₄* List.replicate m.ws.length 0#64) ∗ (m.base2 ↦₆₄* List.replicate m.ws2.length 0#64)) =
      (m.base ↦₆₄* List.replicate (m.ws ++ m.ws2).length 0#64) := by
  rw [List.length_append, ← List.replicate_append_replicate, ConLecheX86.WordArrays.pointsToWords64_append,
    List.length_replicate, ← geom_base2_eq hg]

/-- The area's base is 8-aligned. -/
theorem geom_area_align {m : TblImg} (hg : TblGeom m) : m.base.toNat % 8 = 0 := hg.1

/-- The area is a positive multiple of eight words. -/
theorem geom_area_len {m : TblImg} (hg : TblGeom m) :
    ∃ n : Nat, 1 ≤ n ∧ (m.ws ++ m.ws2).length = 8 * n := by
  rw [List.length_append]; exact hg.2.2.2.2.2.2.2.2.1

/-- The area does not wrap. -/
theorem geom_area_fit {m : TblImg} (hg : TblGeom m) :
    m.base.toNat + 8 * (m.ws ++ m.ws2).length ≤ 2 ^ 64 := by
  rw [List.length_append]; exact hg.2.2.2.2.2.2.2.1

/-- **The byte count the zero side computes from the mask word is the area's.** -/
theorem geom_zmask_eq {m : TblImg} (hg : TblGeom m) :
    (((m.zmask >>> 4) + 1#64) <<< 4).toNat = 8 * (m.ws ++ m.ws2).length := by
  rw [List.length_append]; exact hg.2.2.2.2.2.2.2.2.2

variable [XHost]

/-- **The area's write grant is the two tables'.** -/
theorem acc_join {m : TblImg} {S : BitVec 64} (ha : TblAcc S m) (hg : TblGeom m) :
    WrOK m.base (8 * (m.ws ++ m.ws2).length) := by
  obtain ⟨h1, h2, -⟩ := ha
  rw [geom_base2_eq hg] at h2
  rw [List.length_append, Nat.mul_add]
  intro j hj
  by_cases hjn : j < 8 * m.ws.length
  · exact h1 j hjn
  · have e := h2 (j - 8 * m.ws.length) (by omega)
    have hb := m.base.isLt
    have q : ((m.base + BitVec.ofNat 64 (8 * m.ws.length)).toNat + (j - 8 * m.ws.length)) % 2 ^ 64 =
        (m.base.toNat + j) % 2 ^ 64 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [q] at e
    exact e

omit [XHost] in
/-- The zeroed field's base word. -/
theorem zeroImg_base (m : TblImg) : (zeroImg m).base = m.base := rfl
omit [XHost] in
theorem zeroImg_slot (m : TblImg) : (zeroImg m).slot = m.slot := rfl
omit [XHost] in
theorem zeroImg_mask (m : TblImg) : (zeroImg m).mask = m.mask := rfl
omit [XHost] in
theorem zeroImg_zmask (m : TblImg) : (zeroImg m).zmask = m.zmask := rfl
omit [XHost] in
theorem zeroImg_mask2 (m : TblImg) : (zeroImg m).mask2 = m.mask2 := rfl
omit [XHost] in
theorem zeroImg_base2 (m : TblImg) : (zeroImg m).base2 = m.base2 := rfl
omit [XHost] in
/-- The zeroed field's first table: zero words, as many. -/
theorem zeroImg_ws (m : TblImg) : (zeroImg m).ws = List.replicate m.ws.length 0#64 := rfl
omit [XHost] in
/-- The zeroed field's second table: zero words, as many. -/
theorem zeroImg_ws2 (m : TblImg) : (zeroImg m).ws2 = List.replicate m.ws2.length 0#64 := rfl
omit [XHost] in
theorem zeroImg_fr (m : TblImg) : (zeroImg m).fr = frZero m.fr := rfl

end ConLecheX86.Hand.KeptTblArea
