import ConLecheX86.Prove.F5.InstLiftGoRBvar

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F5.InstLift.Go

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift

variable [XHost]

macro "appR_af" : tactic => `(tactic| (repeat (first | exact il_af_base _ | refine il_af_cons ?_)))

omit [XHost] in
/-- The rest of a compound arm's reservation (below its five pushed words) as a callee's return cell, the
callee's reservation `D` and the rest. -/
theorem appR_split (r : BitVec 64) {dd D : Nat} (h : 48 + D ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) (dd - 40) =
      memRegion (r - 48#64) 8 ∗ (memRegion (r - 48#64 - BitVec.ofNat 64 D) D ∗
        memRegion (r - BitVec.ofNat 64 dd) (dd - 48 - D)) := by
  have hr := r.isLt
  have e0 : r - BitVec.ofNat 64 dd = (r - 40#64) - BitVec.ofNat 64 (dd - 40) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e0, region_top_split (n := 8) (by lia) (by lia)]
  have e1 : r - 40#64 - BitVec.ofNat 64 8 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, show dd - 40 - 8 = dd - 48 by lia]
  rw [region_top_split (r := r - 48#64) (n := D) (by lia) (by lia)]
  have e2 : r - 48#64 - BitVec.ofNat 64 D - BitVec.ofNat 64 (dd - 48 - D) =
      r - 40#64 - BitVec.ofNat 64 (dd - 40) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e2]

omit [XHost] in
theorem appR_room (q : BitVec 64) {dd : Nat} (h48 : 48 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (q - BitVec.ofNat 64 dd) (dd - 40) =
      memRegion (q - 48#64) 8 ∗ memRegion (q - 48#64 - BitVec.ofNat 64 (dd - 48)) (dd - 48) := by
  rw [appR_split q (D := dd - 48) (by lia) hd, show dd - 48 - (dd - 48) = 0 by lia, memRegion_zero,
    sepConj_emp]

/-- A callee's stack 48 bytes below the entry's (`D + 48 ≤ dd`). -/
theorem appR_stk {dd D : Nat} {r : BitVec 64} (h : StackAt dd r) (hD : 48 + D ≤ dd) :
    StackAt D (r - 48#64) := by
  have hr := r.isLt
  have key : ∀ j, j < D + 8 → ((r - BitVec.ofNat 64 dd).toNat + (dd - 48 - D + j)) % 2 ^ 64 =
      ((r - 48#64 - BitVec.ofNat 64 D).toNat + j) % 2 ^ 64 := by
    intro j _
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := h.1 (dd - 48 - D + j) (by lia); rwa [key j hj] at this
  · have := h.2 (dd - 48 - D + j) (by lia); rwa [key j hj] at this

end ConLecheX86.Prove.F5.InstLift.Go
