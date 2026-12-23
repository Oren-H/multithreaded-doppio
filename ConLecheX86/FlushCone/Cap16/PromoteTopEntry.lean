import ConLecheX86.FlushCone.Cap16.PromoteTopTable
import ConLecheX86.FlushCone.Cap16.PartTopValue

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells u32At kindOf crecSize)
open ConLecheX86.Prove.F7 (LimitCell)
open ConLecheX86.Prove.F5c (StackCells StackFit)

namespace ConLecheX86.Prove.Cap16.Top.Entry

open ConLecheX86.Prove.Cap16
open ConLecheX86.Prove.Cap16.Top
open ConLecheX86.Prove.Cap16.TopValue (sat_close_body Spat)

variable [XHost]

/-! ## The two reshapings of the assertion -/

/-- **The frame of the entry**: the five words the four pushes and the `subq` take, and the area left below
them. The caller's own slack (`StackFit`'s `need`) is what makes the split legal. -/
theorem area_frame40 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    StackCells lo r =
      (memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗
          memRegion (r - 32#64) 8 ∗ memRegion (r - 40#64) 8) ∗
        StackCells lo (r - BitVec.ofNat 64 40) := by
  have hr := r.isLt
  have e : ∀ n : Nat, n ≤ 40 → (r - BitVec.ofNat 64 n).toNat = r.toNat - n := by
    intro n hn
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  show memRegion lo (r.toNat - lo.toNat) = _
  rw [memRegion_split_below (n := 40) h]
  refine congr (congrArg _ ?_) ?_
  ·
    rw [show (40 : Nat) = 8 + (8 + (8 + (8 + 8))) from rfl,
      memRegion_split (r - BitVec.ofNat 64 40) 8 (8 + (8 + (8 + 8))),
      memRegion_split (r - BitVec.ofNat 64 40 + BitVec.ofNat 64 8) 8 (8 + (8 + 8)),
      memRegion_split (r - BitVec.ofNat 64 40 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 (8 + 8),
      memRegion_split (r - BitVec.ofNat 64 40 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8
        + BitVec.ofNat 64 8) 8 8]
    have a1 : r - BitVec.ofNat 64 40 + BitVec.ofNat 64 8 = r - 32#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have a2 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have a3 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have a4 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rw [a1, a2, a3, a4]
    · ac_rfl
    all_goals omega
  · show memRegion lo (r.toNat - 40 - lo.toNat) = memRegion lo ((r - BitVec.ofNat 64 40).toNat - lo.toNat)
    rw [e 40 (by omega)]

/-! ## The model side, as one premised obligation -/

/-! ## The region -/

end ConLecheX86.Prove.Cap16.Top.Entry
