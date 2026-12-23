import ConLecheX86.Prove.Lvl.LvlLemmas
import X86WP.Mech.CallRoom
import X86WP.Heap.Extra
import X86WP.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Lvl.LvlC

variable [XHost]

omit [XHost] in
theorem callEntry_rsp' (s : MachineData) (ra : Int64) :
    (callEntry s ra).noMem.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
theorem callEntry_r14' (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
theorem callEntry_r15' (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.r15 = s.regs.r15 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
theorem callEntry_rdi (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
theorem callEntry_rsi (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.rsi = s.regs.rsi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
theorem callEntry_rdx (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.rdx = s.regs.rdx := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
theorem callEntry_rcx (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.rcx = s.regs.rcx := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
theorem rsp_split8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  have hrl := r.isLt
  have hsub : (r - 8#64).toNat = r.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [memRegion_split_below (n := 8) (by omega), hsub]

end ConLecheX86.Prove.Lvl.LvlC
