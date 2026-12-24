import ConLecheX86.Prove.F11.G0.FvarGo
import ConLecheX86.Prove.F11.G0.FvarGoMiss
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.Walk.Wrap

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F11.G0.FvarRange

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0 ConLecheX86.Prove.F11.G0.FvarRangeCode
  ConLecheX86.Prove.F11.G0.Fvar ConLecheX86.Prove.F11.G0.FvarGo

variable [XHost]

/-- The low 32 bits of the entry's `rdi`: the expression handle `e`. -/
abbrev eOf (t : MachineData) : Nat := t.regs.rdi.toBitVec.toNat % 2 ^ 32

omit [XHost] in
/-- The stack area below `r` as its two top words and the rest. -/
theorem area_top2 (lo r : BitVec 64) (h : lo.toNat + 16 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion lo ((r - 16#64).toNat - lo.toNat)) := by
  have hr := r.isLt
  have e : r.toNat - lo.toNat = ((r - 16#64).toNat - lo.toNat) + 8 + 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e, memRegion_split lo _ 8 (by omega), memRegion_split lo _ 8 (by omega)]
  have a1 : lo + BitVec.ofNat 64 ((r - 16#64).toNat - lo.toNat) = r - 16#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have a2 : lo + BitVec.ofNat 64 ((r - 16#64).toNat - lo.toNat + 8) = r - 8#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [a1, a2]
  simp only [sepConj_assoc]
  rw [sepConj_comm (memRegion lo ((r - 16#64).toNat - lo.toNat))]
  simp only [sepConj_assoc]
  rw [sepConj_left_comm (memRegion (r - 16#64) 8) (memRegion (r - 8#64) 8)]

end ConLecheX86.Prove.F11.G0.FvarRange
