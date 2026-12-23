import ConLecheX86.Hand.Flush.ZeroSideE7Defs

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.Cap16.ZeroSide
open ConLecheX86.F2.Flush.ZeroSide
open ConLecheX86.Hand.Flush.ZeroSideE7

namespace ConLecheX86.Hand.Flush.ZeroSideLX

variable [XHost]

/-- `S_LX_BASE`: the offset of the level memo's base word from `S`. -/
abbrev oLxBase : BitVec 64 := 3632#64

/-- `C_LX_BYTES`: the level memo's area in bytes. -/
abbrev cLxBytes : Nat := 33554432

/-- The ghost values: those of `zsCE7`, the base word's value and the area's words at the entry. -/
structure ZsArgsLX extends ZsArgsE7 where
  /-- the value of the word at `S + S_LX_BASE`: the area's first byte -/
  lxP : BitVec 64
  /-- the area's words at the entry -/
  lxWs : List (BitVec 64)

/-- The level memo's area as an `Area`. -/
abbrev ZsArgsLX.lx (x : ZsArgsLX) : Area := ⟨x.lxP, x.lxWs⟩

/-- The memory of a call: the base word and the area, then the memory of `zsCE7`. -/
abbrev ZsCellsLX (x : ZsArgsLX) (S : BitVec 64) : SepProp :=
  (((S + oLxBase) ↦₆₄ x.lxP) ∗ (x.lxP ↦₆₄* x.lxWs)) ∗ ZsCellsE7 x.toZsArgsE7 S

/-- The clauses: those of `zsCE7`, the area as `cap_zero_words` needs it, and its size `C_LX_BYTES`. -/
def ZsArgsOKLX (x : ZsArgsLX) (S : BitVec 64) : Prop :=
  ZsArgsOKE7 x.toZsArgsE7 S ∧ x.lx.OK ∧ x.lx.n = cLxBytes

/-- The access facts: those of `zsCE7`, the area written and the base word read. -/
def ZsArgsAccLX (x : ZsArgsLX) (S : BitVec 64) : Prop :=
  ZsArgsAccE7 x.toZsArgsE7 S ∧ WrOK x.lx.p x.lx.n ∧ RdOK (S + oLxBase) 8

def zsCLX : Contract ZsArgsLX where
  pre x t := ZsCellsLX x t.regs.r14.toBitVec
  args x t := ZsArgsOKLX x t.regs.r14.toBitVec
  acc x t := ZsArgsAccLX x t.regs.r14.toBitVec
  post x t s :=
    (((t.regs.r14.toBitVec + oLxBase) ↦₆₄ x.lxP) ∗ (x.lxP ↦₆₄* List.replicate x.lxWs.length 0#64)) ∗
      zsCE7.post x.toZsArgsE7 t s
  res _ t s := s.regs.rdx = t.regs.rdx ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9

end ConLecheX86.Hand.Flush.ZeroSideLX
