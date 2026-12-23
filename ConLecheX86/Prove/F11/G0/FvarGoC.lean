import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import Kraken.X64.Parser
import ConLecheX86.Prove.F11.View
import ConLecheX86.Prove.F11.Slot
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.F11.G0.Code
import ConLecheX86.Prove.F11.G0.FvarModel

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F11.G0.FvarGo

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0.FvarRangeCode ConLecheX86.Prove.F11.G0.Fvar

/-- The T14 kind of the fvar-range walk (R0 `WM_OFF_FVR` = 7 * C_WALK_BYTES). -/
abbrev fvKind : Nat := 7

/-- **What a live slot of kind 7 holds**: one less than the memo-free range of the key's node. -/
def FvSlot (st : Store) (key : BitVec 64) (res : BitVec 32) : Prop := res.toNat + 1 = fvP st key.toNat

variable [XHost]

/-- The node shapes the walk memoises (tags 5, 6, 7, 8, 11). -/
def IsComp : NodeE → Prop
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. => True
  | _ => False

/-! ## The returns -/

omit [XHost] in
/-- The stack area below `r` as its four top words and the rest. -/
theorem area_top4 (lo r : BitVec 64) (h : lo.toNat + 32 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ memRegion lo ((r - 32#64).toNat - lo.toNat)))) := by
  have hr := r.isLt
  have e : r.toNat - lo.toNat = ((r - 32#64).toNat - lo.toNat) + 8 + 8 + 8 + 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e, memRegion_split lo _ 8 (by omega), memRegion_split lo _ 8 (by omega), memRegion_split lo _ 8 (by omega),
    memRegion_split lo _ 8 (by omega)]
  have a1 : lo + BitVec.ofNat 64 ((r - 32#64).toNat - lo.toNat) = r - 32#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have a2 : lo + BitVec.ofNat 64 ((r - 32#64).toNat - lo.toNat + 8) = r - 24#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have a3 : lo + BitVec.ofNat 64 ((r - 32#64).toNat - lo.toNat + 8 + 8) = r - 16#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have a4 : lo + BitVec.ofNat 64 ((r - 32#64).toNat - lo.toNat + 8 + 8 + 8) = r - 8#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [a1, a2, a3, a4]
  simp only [sepConj_assoc]
  rw [sepConj_comm (memRegion lo ((r - 32#64).toNat - lo.toNat))]
  simp only [sepConj_assoc]
  rw [sepConj_left_comm (memRegion (r - 16#64) 8) (memRegion (r - 8#64) 8),
    sepConj_left_comm (memRegion (r - 24#64) 8) (memRegion (r - 8#64) 8),
    sepConj_left_comm (memRegion (r - 32#64) 8) (memRegion (r - 8#64) 8),
    sepConj_left_comm (memRegion (r - 24#64) 8) (memRegion (r - 16#64) 8),
    sepConj_left_comm (memRegion (r - 32#64) 8) (memRegion (r - 16#64) 8),
    sepConj_left_comm (memRegion (r - 32#64) 8) (memRegion (r - 24#64) 8)]

end ConLecheX86.Prove.F11.G0.FvarGo
