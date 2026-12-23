import ConLecheX86.Prove.F10.PrepC
import ConLecheX86.Prove.F0.LayoutCells

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout (words64_zero words32_zero)
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells)

namespace ConLecheX86.Prove.F10.PartOrder

/-! ## Zero bytes as cells -/

theorem word64_of_zbytes (a : BitVec 64) :
    (a ↦ₛ List.replicate 8 (0 : BitVec 8)) = (a ↦₆₄ (0 : BitVec 64)) := by
  have h := words64_zero a 1
  simp only [List.replicate, pointsToWords64, sepConj_emp] at h
  simpa using h.symm

theorem words32_of_zbytes (a : BitVec 64) (n : Nat) :
    (a ↦ₛ List.replicate (4 * n) (0 : BitVec 8)) = (a ↦₃₂* List.replicate n (0 : BitVec 32)) :=
  (words32_zero a n).symm

/-! ## The ghost and its `args`-side fact -/

/-! ## The bridge -/

end ConLecheX86.Prove.F10.PartOrder
