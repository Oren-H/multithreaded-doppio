import ConLecheX86.Prove.F9.Words32RO

open Kraken.X64

open X86WP.Heap SepProp

namespace ConLecheX86.Prove.F9.Lp

open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_cons words32RO_split)

/-- The list around its first cell (the count), at the effective address of `(%a)`. -/
theorem words32RO_split0 (a : BitVec 64) (vs : List (BitVec 32)) (h : 0 < vs.length) :
    pointsToWords32RO a vs = ((a ↦₃₂ᵣ vs.getD 0 0#32) ∗ pointsToWords32RO (a + 4#64) (vs.drop 1)) := by
  cases vs with
  | nil => simp at h
  | cons v vs => rw [pointsToWords32RO_cons]; rfl

/-- The list around cell `j + 1`, at the effective address of `4(%a,%j,4)`. -/
theorem words32RO_splitB1 (a j : BitVec 64) (vs : List (BitVec 32)) (hj : j.toNat + 1 < vs.length) :
    pointsToWords32RO a vs =
      (pointsToWords32RO a (vs.take (j.toNat + 1)) ∗ ((a + j * 4#64 + 4#64) ↦₃₂ᵣ vs.getD (j.toNat + 1) 0#32) ∗
        pointsToWords32RO (a + j * 4#64 + 4#64 + 4#64) (vs.drop (j.toNat + 1 + 1))) := by
  have e : a + BitVec.ofNat 64 (j.toNat + 1) * 4#64 = a + j * 4#64 + 4#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have := words32RO_split a vs (j.toNat + 1) hj
  rw [e] at this
  exact this

end ConLecheX86.Prove.F9.Lp
