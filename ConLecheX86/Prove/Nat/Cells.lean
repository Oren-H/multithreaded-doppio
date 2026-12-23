import X86WP.Heap.Extra
import ConLecheX86.Pilot.WordArrays

open Kraken.X64

open X86WP.Heap SepProp

namespace ConLecheX86.Prove.Nat.Cells

/-! ## A word array around cell `j - 1` -/

theorem addr_top (a j : BitVec 64) : a + (j - 1#64) * 8#64 = a + j * 8#64 - 8#64 := by
  rw [BitVec.mul_comm (j - 1#64), BitVec.mul_sub, BitVec.mul_one, BitVec.mul_comm 8#64 j,
    BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

/-- An owned word array around cell `j - 1` (`0 < j ≤ |ws|`), the cell at `a + j * 8 - 8`. -/
theorem words_splitTop (a j : BitVec 64) (ws : List (BitVec 64)) (h0 : 0 < j.toNat) (hj : j.toNat ≤ ws.length) :
    (a ↦₆₄* ws) =
      (a ↦₆₄* ws.take (j.toNat - 1)) ∗ ((a + j * 8#64 - 8#64) ↦₆₄ ws.getD (j.toNat - 1) 0#64) ∗
        ((a + j * 8#64) ↦₆₄* ws.drop j.toNat) := by
  have hj1 : (j - 1#64).toNat = j.toNat - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h := ConLecheX86.WordArrays.words_splitB a (j - 1#64) ws (by omega)
  have e2 : a + j * 8#64 - 8#64 + 8#64 = a + j * 8#64 := BitVec.sub_add_cancel _ _
  rw [hj1, addr_top, e2, Nat.sub_add_cancel h0] at h
  exact h

/-! ## The out buffer, word by word -/

theorem out_take (W o : List (BitVec 64)) {i : Nat} (hW : W.length = i) : (W ++ o.drop i).take i = W :=
  List.take_left' hW

theorem out_drop (W o : List (BitVec 64)) {i : Nat} (hW : W.length = i) :
    (W ++ o.drop i).drop (i + 1) = o.drop (i + 1) := by
  subst hW; simp [List.drop_append, List.drop_drop, Nat.add_comm]

theorem new_take (W o : List (BitVec 64)) (v : BitVec 64) {i : Nat} (hW : W.length = i) :
    ((W ++ [v]) ++ o.drop (i + 1)).take i = W := by
  subst hW; rw [List.append_assoc, List.take_left' rfl]

theorem new_getD (W o : List (BitVec 64)) (v : BitVec 64) {i : Nat} (hW : W.length = i) :
    ((W ++ [v]) ++ o.drop (i + 1)).getD i 0#64 = v := by
  subst hW; simp [List.getD_eq_getElem?_getD]

theorem new_drop (W o : List (BitVec 64)) (v : BitVec 64) {i : Nat} (hW : W.length = i) :
    ((W ++ [v]) ++ o.drop (i + 1)).drop (i + 1) = o.drop (i + 1) :=
  List.drop_left' (by simp [hW])

/-! ## Branch facts -/

/-! ## A carry or borrow register held as a mask: 0 or all ones -/

end ConLecheX86.Prove.Nat.Cells
