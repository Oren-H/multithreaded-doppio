import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP.Heap SepProp
open ConLecheX86.Prove.F11.Leaf

namespace ConLecheX86.F2.Prove.F11.Leaf.FamKeyCells
open_if_ns ConLecheX86.Prove.F11.Leaf.FamKeyCells ConLecheX86.Prove.F11.Leaf ConLecheX86.Prove.F11 ConLecheX86.Prove

theorem w32_splitB (a j : BitVec 64) (vs : List (BitVec 32)) (hj : j.toNat < vs.length) :
    X86WP.Heap.pointsToWords32 a vs =
      X86WP.Heap.pointsToWords32 a (vs.take j.toNat) ∗ ((a + j * 4#64) ↦₃₂ vs.getD j.toNat 0#32) ∗
        X86WP.Heap.pointsToWords32 (a + j * 4#64 + 4#64) (vs.drop (j.toNat + 1)) := by
  have e : BitVec.ofNat 64 (4 * j.toNat) = j * 4#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  conv => lhs; rw [← List.take_append_drop j.toNat vs]
  rw [X86WP.Heap.WordList.words32_append, List.drop_eq_getElem_cons hj, X86WP.Heap.pointsToWords32_cons, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt hj), e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    Option.getD_some]

/-- One u32 cell, read-only (`ro`) or owned. -/
def Cell32 (ro : Bool) (a : BitVec 64) (v : BitVec 32) : SepProp :=
  if ro then a ↦₃₂ᵣ v else a ↦₃₂ v

/-- A parameter list around cell `j` (a 64-bit index register). -/
theorem listCells_splitB (ro : Bool) (A j : BitVec 64) (vs : List (BitVec 32)) (hj : j.toNat < vs.length) :
    ListCells ro A vs = ListCells ro A (vs.take j.toNat) ∗ Cell32 ro (A + j * 4#64) (vs.getD j.toNat 0#32) ∗
      ListCells ro (A + j * 4#64 + 4#64) (vs.drop (j.toNat + 1)) := by
  cases ro
  · simp only [ListCells, Cell32, Bool.false_eq_true, ↓reduceIte]; exact w32_splitB A j vs hj
  · simp only [ListCells, Cell32, ↓reduceIte]; exact ConLecheX86.Prove.F9.words32RO_splitB A j vs hj

/-- A bound read at `Nat` (one stated at `Handle` is invisible to `omega`). -/
theorem natLt {a b : Nat} (h : a < b) : a < b := h

end ConLecheX86.F2.Prove.F11.Leaf.FamKeyCells
