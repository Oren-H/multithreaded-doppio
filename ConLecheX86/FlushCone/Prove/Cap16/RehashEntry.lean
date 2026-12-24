import ConLecheX86.FlushCone.Prove.Cap16.RehashStart
import ConLecheX86.FlushCone.Prove.Cap16.RehashCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16

variable [XHost]

/-- `cap_zero_words`'s post as the words it zeroed. -/
theorem zwC_post_eq (y : ZeroSide.ZwArgs) (t s : MachineData) :
    ZeroSide.zwC.post y t s = (y.p ↦₆₄* List.replicate y.ws.length 0#64) := rfl

omit [XHost] in
/-- The 16 granted bytes as the pad and one callee's return cell. -/
theorem frame16 (r : BitVec 64) :
    memRegion (r - 16#64) 16 = memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  have h := memRegion_split (r - 16#64) 8 8 (by lia)
  have e : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e] at h
  show memRegion (r - 16#64) (8 + 8) = _
  exact h

/-- The callee's return cell at a call made after the 8-byte pad: the lowest 8 of the 16 granted bytes. -/
theorem stackAt_call {r : BitVec 64} (h : StackAt 16 r) : StackAt 0 (r - 8#64 - 8) := by
  obtain ⟨hr, hw⟩ := h
  have e : r - 8#64 - 8 - BitVec.ofNat 64 0 = r - BitVec.ofNat 64 16 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine ⟨?_, ?_⟩
  · show RdOK (r - 8#64 - 8 - BitVec.ofNat 64 0) (0 + 8)
    rw [e]
    exact hr.within (by simp only [BitVec.sub_self, BitVec.toNat_zero]; lia)
  · show WrOK (r - 8#64 - 8 - BitVec.ofNat 64 0) (0 + 8)
    rw [e]
    exact hw.within (by simp only [BitVec.sub_self, BitVec.toNat_zero]; lia)

end ConLecheX86.Prove.Cap16
