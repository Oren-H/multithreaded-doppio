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

/-- `W_FMASK`: the offset of the masks' table from `S`. -/
abbrev oFmask : BitVec 64 := 2850816#64

/-- `C_FMASK_BYTES`: FMASK in bytes (16,384 slots of 2 words). -/
abbrev cFmaskBytes : Nat := 262144

/-- `S_CTX_TOP`: the offset of the open context's count word from `S`. -/
abbrev oCtxTop : BitVec 64 := 3672#64

/-- `S_ASK_BASE`: the offset of the base word of the states' table from `S`. -/
abbrev oAskBase : BitVec 64 := 3688#64

/-- `C_ASK_BYTES`: the states' table in bytes. -/
abbrev cAskBytes : Nat := 33554432

/-- `W_RK`: the offset of the table of the kept answers about recursors from `S`. -/
abbrev oRk : BitVec 64 := 56623104#64

abbrev cRkBytes : Nat := 1081344

abbrev oNq : BitVec 64 := 58265664#64
abbrev oNqA : BitVec 64 := 58265672#64

/-- The ghost values: those of `zsCLX8`, the base word's value, the count word and the table's words at the
entry, and LONGV's and FMASK's words at the entry. -/
structure ZsArgsPW extends ZsArgsLX8 where
  /-- the value of the word at `S + S_PWM_BASE`: the table's first byte -/
  pwmP : BitVec 64
  /-- the table's words at the entry -/
  pwmWs : List (BitVec 64)
  /-- the count word at `S + S_PWM_COUNT` at the entry -/
  pwmCount : BitVec 64
  /-- LONGV's words at `S + W_LONGV` at the entry -/
  longWs : List (BitVec 64)
  /-- FMASK's words at `S + W_FMASK` at the entry -/
  maskWs : List (BitVec 64)
  /-- the word at `S + S_CTX_TOP` at the entry: how many entries the open context has -/
  ctxTop : BitVec 64
  /-- the value of the word at `S + S_ASK_BASE`: the states' table's first byte -/
  askP : BitVec 64
  /-- the states' table's words at the entry -/
  askWs : List (BitVec 64)
  /-- the words at `S + W_RK` at the entry: the kept answers about recursors -/
  rkWs : List (BitVec 64)
  /-- the count at `S + W_NQ` at the entry: how many level name questions are asked later -/
  nq : BitVec 64
  /-- the account at `S + W_NQ_A` at the entry: what the tries may spend -/
  nqA : BitVec 64

/-- PWM's table as an `Area`. -/
abbrev ZsArgsPW.pwm (x : ZsArgsPW) : Area := ⟨x.pwmP, x.pwmWs⟩
/-- LONGV as an `Area` at `S`. -/
abbrev ZsArgsPW.tbl3 (x : ZsArgsPW) (S : BitVec 64) : Area := ⟨S + oLongv, x.longWs⟩
/-- FMASK as an `Area` at `S`. -/
abbrev ZsArgsPW.mask (x : ZsArgsPW) (S : BitVec 64) : Area := ⟨S + oFmask, x.maskWs⟩

/-- The table of the states met before as an `Area`. -/
abbrev ZsArgsPW.ask (x : ZsArgsPW) : Area := ⟨x.askP, x.askWs⟩
/-- The table of the kept answers about recursors as an `Area` at `S`. -/
abbrev ZsArgsPW.rk (x : ZsArgsPW) (S : BitVec 64) : Area := ⟨S + oRk, x.rkWs⟩

/-- The memory of a call: the base word, the count word and the table, LONGV, FMASK, the open context's count, the states' base word and table, the kept answers about recursors, the count and the account of the questions asked later, then the memory of `zsCLX8`. -/
abbrev ZsCellsPW (x : ZsArgsPW) (S : BitVec 64) : SepProp :=
  (((S + oPwmBase) ↦₆₄ x.pwmP) ∗ ((S + oPwmCount) ↦₆₄ x.pwmCount) ∗ (x.pwmP ↦₆₄* x.pwmWs) ∗
      ((S + oLongv) ↦₆₄* x.longWs) ∗ ((S + oFmask) ↦₆₄* x.maskWs) ∗ ((S + oCtxTop) ↦₆₄ x.ctxTop) ∗
      ((S + oAskBase) ↦₆₄ x.askP) ∗ (x.askP ↦₆₄* x.askWs) ∗ ((S + oRk) ↦₆₄* x.rkWs) ∗ ((S + oNq) ↦₆₄ x.nq) ∗ ((S + oNqA) ↦₆₄ x.nqA)) ∗
    ZsCellsLX8 x.toZsArgsLX8 S

def ZsArgsOKPW (x : ZsArgsPW) (S : BitVec 64) : Prop :=
  ZsArgsOKLX8 x.toZsArgsLX8 S ∧ x.pwm.OK ∧ x.pwm.n = cPwmBytes ∧
    ((x.tbl3 S).OK ∧ (x.tbl3 S).n = cLongvBytes) ∧ (x.mask S).OK ∧ (x.mask S).n = cFmaskBytes ∧ x.ask.OK ∧ x.ask.n = cAskBytes ∧
    (x.rk S).OK ∧ (x.rk S).n = cRkBytes

/-- The access facts: those of `zsCLX8`, the table written, the base word read and the count word written,
LONGV and FMASK written, the open context's count written, the count and the account of the questions asked later written. -/
def ZsArgsAccPW (x : ZsArgsPW) (S : BitVec 64) : Prop :=
  ZsArgsAccLX8 x.toZsArgsLX8 S ∧ WrOK x.pwm.p x.pwm.n ∧ RdOK (S + oPwmBase) 8 ∧ WrOK (S + oPwmCount) 8 ∧
    WrOK (x.tbl3 S).p (x.tbl3 S).n ∧ WrOK (x.mask S).p (x.mask S).n ∧ WrOK (S + oCtxTop) 8 ∧
    WrOK x.ask.p x.ask.n ∧ RdOK (S + oAskBase) 8 ∧ WrOK (x.rk S).p (x.rk S).n ∧
    WrOK (S + oNq) 8 ∧ WrOK (S + oNqA) 8

def zsCPW : Contract ZsArgsPW where
  pre x t := ZsCellsPW x t.regs.r14.toBitVec
  args x t := ZsArgsOKPW x t.regs.r14.toBitVec
  acc x t := ZsArgsAccPW x t.regs.r14.toBitVec
  post x t s :=
    (((t.regs.r14.toBitVec + oPwmBase) ↦₆₄ x.pwmP) ∗ ((t.regs.r14.toBitVec + oPwmCount) ↦₆₄ 0#64) ∗
      (x.pwmP ↦₆₄* List.replicate x.pwmWs.length 0#64) ∗
      ((t.regs.r14.toBitVec + oLongv) ↦₆₄* List.replicate x.longWs.length 0#64) ∗
      ((t.regs.r14.toBitVec + oFmask) ↦₆₄* List.replicate x.maskWs.length 0#64) ∗
      ((t.regs.r14.toBitVec + oCtxTop) ↦₆₄ 0#64) ∗ ((t.regs.r14.toBitVec + oAskBase) ↦₆₄ x.askP) ∗
      (x.askP ↦₆₄* List.replicate x.askWs.length 0#64) ∗
      ((t.regs.r14.toBitVec + oRk) ↦₆₄* List.replicate x.rkWs.length 0#64) ∗
      ((t.regs.r14.toBitVec + oNq) ↦₆₄ 0#64) ∗ ((t.regs.r14.toBitVec + oNqA) ↦₆₄ 0#64)) ∗
    zsCLX8.post x.toZsArgsLX8 t s
  res _ t s := s.regs.rdx = t.regs.rdx ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9

theorem zsCPW_pre (x : ZsArgsPW) (t : MachineData) :
    zsCPW.pre x t.noMem = ZsCellsPW x t.regs.r14.toBitVec := rfl

end ConLecheX86.Hand.Flush.ZeroSidePW
