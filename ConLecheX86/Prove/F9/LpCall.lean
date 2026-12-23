import ConLecheX86.Prove.F9.LpCuts
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Mech.CallRoom
import X86WP.Heap.Extra

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk

namespace ConLecheX86.Prove.F9.Lp

theorem callEntry_rsp' (s : MachineData) (ra : Int64) :
    (callEntry s ra).noMem.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

variable [XHost]

end ConLecheX86.Prove.F9.Lp
