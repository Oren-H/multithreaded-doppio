import ConLecheX86.F2.Prove.Walk.GoPBase

open Kraken.X64

namespace ConLecheX86.F2.Prove.Walk.GoP

theorem r12_up {a b d u v : BitVec 64} (h : a = b + 4#64) (hb : b = v + d * 4#64) (hu : u = d + 1#64) : a = v + u * 4#64 := by
  rw [h, hb, hu, BitVec.add_mul, BitVec.one_mul, BitVec.add_assoc]

theorem r12_down {s t : MachineData} (h : s.regs.r12.toBitVec = t.regs.r12.toBitVec + 4#64) : (⟨s.regs.r12.toBitVec - 4#64⟩ : UInt64) = t.regs.r12 :=
  UInt64.toBitVec_inj.mp (by show s.regs.r12.toBitVec - 4#64 = _; rw [h, BitVec.add_sub_cancel])

end ConLecheX86.F2.Prove.Walk.GoP
