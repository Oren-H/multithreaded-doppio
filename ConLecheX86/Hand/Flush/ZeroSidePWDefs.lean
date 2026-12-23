import ConLecheX86.Hand.Flush.ZeroSideLX8Defs

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.Cap16.ZeroSide
open ConLecheX86.F2.Flush.ZeroSide
open ConLecheX86.Hand.Flush.ZeroSideE7
open ConLecheX86.Hand.Flush.ZeroSideLX
open ConLecheX86.Hand.Flush.ZeroSideE8
open ConLecheX86.Hand.Flush.ZeroSideLX8

namespace ConLecheX86.Hand.Flush.ZeroSidePW

variable [XHost]

/-- `S_PWM_BASE`: the offset of PWM's base word from `S`. -/
abbrev oPwmBase : BitVec 64 := 1576#64
/-- `S_PWM_COUNT`: the offset of PWM's count word from `S`. -/
abbrev oPwmCount : BitVec 64 := 1584#64

abbrev oLongv : BitVec 64 := 2490368#64

/-- `C_PWM_BYTES`: PWM's table in bytes. -/
abbrev cPwmBytes : Nat := 16777216

abbrev cLongvBytes : Nat := 147456

/-- The ghost values: those of `zsCLX8`, the base word's value, the count word and the table's words at the
entry, and LONGV's words at the entry. -/
structure ZsArgsPW extends ZsArgsLX8 where
  /-- the value of the word at `S + S_PWM_BASE`: the table's first byte -/
  pwmP : BitVec 64
  /-- the table's words at the entry -/
  pwmWs : List (BitVec 64)
  /-- the count word at `S + S_PWM_COUNT` at the entry -/
  pwmCount : BitVec 64
  /-- LONGV's words at `S + W_LONGV` at the entry -/
  longWs : List (BitVec 64)

/-- PWM's table as an `Area`. -/
abbrev ZsArgsPW.pwm (x : ZsArgsPW) : Area := ⟨x.pwmP, x.pwmWs⟩
/-- LONGV as an `Area` at `S`. -/
abbrev ZsArgsPW.tbl3 (x : ZsArgsPW) (S : BitVec 64) : Area := ⟨S + oLongv, x.longWs⟩

/-- The memory of a call: the base word, the count word and the table, LONGV, then the memory of `zsCLX8`. -/
abbrev ZsCellsPW (x : ZsArgsPW) (S : BitVec 64) : SepProp :=
  (((S + oPwmBase) ↦₆₄ x.pwmP) ∗ ((S + oPwmCount) ↦₆₄ x.pwmCount) ∗ (x.pwmP ↦₆₄* x.pwmWs) ∗
      ((S + oLongv) ↦₆₄* x.longWs)) ∗
    ZsCellsLX8 x.toZsArgsLX8 S

def ZsArgsOKPW (x : ZsArgsPW) (S : BitVec 64) : Prop :=
  ZsArgsOKLX8 x.toZsArgsLX8 S ∧ x.pwm.OK ∧ x.pwm.n = cPwmBytes ∧
    (x.tbl3 S).OK ∧ (x.tbl3 S).n = cLongvBytes

/-- The access facts: those of `zsCLX8`, the table written, the base word read and the count word written,
LONGV written. -/
def ZsArgsAccPW (x : ZsArgsPW) (S : BitVec 64) : Prop :=
  ZsArgsAccLX8 x.toZsArgsLX8 S ∧ WrOK x.pwm.p x.pwm.n ∧ RdOK (S + oPwmBase) 8 ∧ WrOK (S + oPwmCount) 8 ∧
    WrOK (x.tbl3 S).p (x.tbl3 S).n

def zsCPW : Contract ZsArgsPW where
  pre x t := ZsCellsPW x t.regs.r14.toBitVec
  args x t := ZsArgsOKPW x t.regs.r14.toBitVec
  acc x t := ZsArgsAccPW x t.regs.r14.toBitVec
  post x t s :=
    (((t.regs.r14.toBitVec + oPwmBase) ↦₆₄ x.pwmP) ∗ ((t.regs.r14.toBitVec + oPwmCount) ↦₆₄ 0#64) ∗
      (x.pwmP ↦₆₄* List.replicate x.pwmWs.length 0#64) ∗
      ((t.regs.r14.toBitVec + oLongv) ↦₆₄* List.replicate x.longWs.length 0#64)) ∗
    zsCLX8.post x.toZsArgsLX8 t s
  res _ t s := s.regs.rdx = t.regs.rdx ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9

theorem zsCPW_pre (x : ZsArgsPW) (t : MachineData) :
    zsCPW.pre x t.noMem = ZsCellsPW x t.regs.r14.toBitVec := rfl

end ConLecheX86.Hand.Flush.ZeroSidePW
