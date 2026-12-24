import ConLecheX86.F2.Prove.F1.Gap.FarOK

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.F1.Apply (IdImg IdCells xmB offIds)

namespace ConLecheX86.F2.Prove.F1.Gap

variable [XHost]

/-- **The contract of `msk_off`** (32 bytes of stack): from the maps' image `m` to `offIds m`; `r8`, `r9`, `r10` = the maps' length; of the other registers `rcx` alone is not kept. -/
def mskOffC : Contract IdImg where
  pre m t := IdCells t.regs.r14.toBitVec m
  args m _ := OffOK m
  post m t _ := IdCells t.regs.r14.toBitVec (offIds m)
  res m t s := (s.regs.r8.toBitVec = BitVec.ofNat 64 (m.cap + m.xl) ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 (m.cap + m.xl) ∧ s.regs.r10.toBitVec = BitVec.ofNat 64 (m.cap + m.xl)) ∧
    s.regs.rax = t.regs.rax ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r11 = t.regs.r11
  ends _ _ _ _ := False
  acc m t := WrOK t.regs.r14.toBitVec 4096 ∧ WrOK (xmB m.ex.base) (4 * m.xl)

end ConLecheX86.F2.Prove.F1.Gap
