import ConLecheX86.Prove.F11.G4.P0bSpec
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P0bCuts

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P0b

variable (T : TierI)

/-! ## The model's pieces (`ib_close_lams`) -/

variable [XHost]

/-- The whole model of `ib_close_lams`. -/
abbrev clM (a : IArgs T ClA) : RM Handle := @closeLams RState T.I a.a.bs a.a.i a.a.body

/-! ## The cut table of `ib_close_lams` -/

/-- The bytes of `D`: `round8 (4 n)`. -/
abbrev clR (a : IArgs T ClA) : Nat := round8 (4 * a.a.bs.length)

/-! ## The model's pieces (`ib_class_gen_rule`) -/

/-- The whole model of `ib_class_gen_rule`. -/
abbrev grM (a : IArgs T GrA) : RM (Option Handle) :=
  @classGenRule RState T.I a.a.g a.a.q.rd.recCls a.a.cvGs a.a.rlvls a.a.c a.a.x

/-- The find? predicate of the hit: a minor slot of class `c` and constructor `C`. -/
def hitP (c : Nat) (C : Handle) : ClassSlot → Bool
  | .minor c' C' _ => c' == c && C' == C
  | .motive _ => false

/-! ## The cut table of `ib_class_gen_rule` -/

/-- The slots, the RD's SLOT array address and recCls (GRO's ghost). -/
abbrev gSlots (a : IArgs T GrA) : List ClassSlot := a.a.g.slots
abbrev rP (a : IArgs T GrA) : Nat := a.a.g.pre.length
abbrev nF (a : IArgs T GrA) : Nat := a.a.x.nF

/-- The frame cells of `ib_class_gen_rule` at `rsp = s`: the return address, the four saved registers, the 15
locals. -/
def gFrameMem (ra : Int64) (t s : MachineData) (lw : List (BitVec 64)) : SepProp :=
  ((s.regs.rsp.toBitVec + 152#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 144#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 136#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 128#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 120#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄* lw)

end ConLecheX86.Prove.F11.G4.P0bCuts
