import ConLecheX86.F2.Flush.ZeroSideDefs

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.Cap16.ZeroSide
open ConLecheX86.F2.Flush.ZeroSide

namespace ConLecheX86.Hand.Flush.ZeroSideE7

variable [XHost]

/-- `W_LPU`: the table's offset from `S`. -/
abbrev oLpuTbl : BitVec 64 := 281018368#64
/-- `W_LPUD + LPUD_N`: the count word's offset from `S` (the code reaches it as `256(%rdi)` with
`rdi = S + W_LPUD`). -/
abbrev oLpudN : BitVec 64 := 276824320#64

structure ZsArgsE7 extends ZsArgsF2 where
  /-- the table's words at `S + W_LPU` at the entry -/
  lpuWs : List (BitVec 64)
  /-- the count word at `S + W_LPUD + LPUD_N` at the entry -/
  lpuCount : BitVec 64

/-- The table as an `Area` at `S`. -/
abbrev ZsArgsE7.lpu (x : ZsArgsE7) (S : BitVec 64) : Area := ⟨S + oLpuTbl, x.lpuWs⟩

abbrev ZsCellsE7 (x : ZsArgsE7) (S : BitVec 64) : SepProp :=
  (((S + oLpuTbl) ↦₆₄* x.lpuWs) ∗ ((S + oLpudN) ↦₆₄ x.lpuCount)) ∗ ZsCellsF2 x.toZsArgsF2 S

def ZsArgsOKE7 (x : ZsArgsE7) (S : BitVec 64) : Prop :=
  ZsArgsOKF2 x.toZsArgsF2 ∧ (x.lpu S).OK ∧ (x.lpu S).n = 16777216

def ZsArgsAccE7 (x : ZsArgsE7) (S : BitVec 64) : Prop :=
  ZsArgsAccF2 x.toZsArgsF2 S ∧ WrOK (x.lpu S).p (x.lpu S).n ∧ WrOK (S + oLpudN) 8

def zsCE7 : Contract ZsArgsE7 where
  pre x t := ZsCellsE7 x t.regs.r14.toBitVec
  args x t := ZsArgsOKE7 x t.regs.r14.toBitVec
  acc x t := ZsArgsAccE7 x t.regs.r14.toBitVec
  post x t s :=
    (((t.regs.r14.toBitVec + oLpuTbl) ↦₆₄* List.replicate x.lpuWs.length 0#64) ∗
      ((t.regs.r14.toBitVec + oLpudN) ↦₆₄ 0#64)) ∗
      zsCF2.post x.toZsArgsF2 t s
  res _ t s := s.regs.rdx = t.regs.rdx ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9

end ConLecheX86.Hand.Flush.ZeroSideE7
