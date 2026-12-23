import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.Env.Halves
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP.Heap SepProp
open ConLecheX86.Prove.Env.Halves (halves)
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_cons)

namespace ConLecheX86.F2.Prove.F11.Blk.RbTail
open_if_ns ConLecheX86.Prove.F11.Blk.RbTail ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

/-- A read-only 64-bit cell is its two read-only 32-bit halves (the read-only analogue of the heap layer's
`pointsTo64_halves`). -/
theorem zRoPointsTo64RO_halves (a v : BitVec 64) :
    (a ↦₆₄ᵣ v) = ((a ↦₃₂ᵣ v.extractLsb' 0 32) ∗ ((a + 4#64) ↦₃₂ᵣ v.extractLsb' 32 32)) := by
  rw [pointsTo64RO_eq, pointsTo32RO_eq, pointsTo32RO_eq]
  have e := pointsToBytesRO_append a
    [(v.extractLsb' 0 32).extractLsb' 0 8, (v.extractLsb' 0 32).extractLsb' 8 8,
      (v.extractLsb' 0 32).extractLsb' 16 8, (v.extractLsb' 0 32).extractLsb' 24 8]
    [(v.extractLsb' 32 32).extractLsb' 0 8, (v.extractLsb' 32 32).extractLsb' 8 8,
      (v.extractLsb' 32 32).extractLsb' 16 8, (v.extractLsb' 32 32).extractLsb' 24 8]
  simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append] at e
  rw [show a + BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1) = a + 4#64 by rfl] at e
  rw [← e]
  congr 1
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega

theorem zRoHalves (a : BitVec 64) (ws : List (BitVec 64)) : (a ↦₆₄ᵣ* ws) = (a ↦₃₂ᵣ* halves ws) := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih =>
    rw [pointsToWords64RO_cons, halves, pointsToWords32RO_cons, pointsToWords32RO_cons,
      zRoPointsTo64RO_halves, ih, sepConj_assoc]
    congr 3
    rw [BitVec.add_assoc]; rfl

end ConLecheX86.F2.Prove.F11.Blk.RbTail
