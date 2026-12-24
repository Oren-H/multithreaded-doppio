import ConLecheX86.F2.Pilot.FourWords
import ConLecheX86.Prove.Nat.Limbs

open Kraken.X64

open ConLecheX86 ConLecheX86.Limbs

namespace ConLecheX86.F2.Prove.Nat.FourBits

/-- Word `j` of a word-wise operation. -/
def opW (op : BitVec 64 → BitVec 64 → BitVec 64) (A B : List (BitVec 64)) (j : Nat) : BitVec 64 := op (A.getD j 0#64) (B.getD j 0#64)

theorem opLoop_one (op : BitVec 64 → BitVec 64 → BitVec 64) (A B : List (BitVec 64)) (i : Nat) : opLoop op A B (i + 1) = opLoop op A B i ++ [opW op A B i] := rfl

theorem opLoop_four (op : BitVec 64 → BitVec 64 → BitVec 64) (A B : List (BitVec 64)) (i : Nat) :
    opLoop op A B (i + 4) = opLoop op A B i ++ [opW op A B i, opW op A B (i + 1), opW op A B (i + 2), opW op A B (i + 3)] := by
  rw [opLoop_one, opLoop_one, opLoop_one, opLoop_one]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- Behind the shorter input's end a word of the longer one stays. -/
theorem opW_tail {op : BitVec 64 → BitVec 64 → BitVec 64} (h0 : ∀ u, op u 0#64 = u) {A B : List (BitVec 64)} {j : Nat} (h : B.length ≤ j) : opW op A B j = A.getD j 0#64 := by
  unfold opW
  rw [show B.getD j 0#64 = 0#64 by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl, h0]

/-- The loop's words in front of the old buffer: as long as the buffer. -/
theorem front_length (op : BitVec 64 → BitVec 64 → BitVec 64) (A B o : List (BitVec 64)) {i : Nat} (h : i ≤ o.length) : (opLoop op A B i ++ o.drop i).length = o.length := by
  rw [List.length_append, List.length_drop, opLoop_length]; omega

/-! ## Comparisons and counters -/

theorem ult_lt {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat := by simpa [BitVec.ult] using h

theorem ult_ge {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat := by simpa [BitVec.ult] using h

theorem sub3 {v : BitVec 64} (h : 3 ≤ v.toNat) : (v - 3#64).toNat = v.toNat - 3 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem inc4 {v : BitVec 64} (h : v.toNat < 2 ^ 60) : (v + 4#64).toNat = v.toNat + 4 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem inc1 {v : BitVec 64} (h : v.toNat < 2 ^ 60) : (v + 1#64).toNat = v.toNat + 1 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

end ConLecheX86.F2.Prove.Nat.FourBits
