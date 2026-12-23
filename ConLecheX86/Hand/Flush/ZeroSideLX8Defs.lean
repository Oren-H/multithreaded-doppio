import ConLecheX86.Hand.Flush.ZeroSideLXDefs
import ConLecheX86.Hand.Flush.ZeroSideE8Defs

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.Cap16.ZeroSide
open ConLecheX86.F2.Flush.ZeroSide
open ConLecheX86.Hand.Flush.ZeroSideE7
open ConLecheX86.Hand.Flush.ZeroSideLX
open ConLecheX86.Hand.Flush.ZeroSideE8

namespace ConLecheX86.Hand.Flush.ZeroSideLX8

variable [XHost]

/-- `W_LPU2`: the side table's offset from `S`. -/
abbrev oLpu2Tbl : BitVec 64 := 297795584#64
/-- `W_LPUD + LPUD2_N`: the second count word's offset from `S` (the code reaches it as `768(%rdi)` with
`rdi = S + W_LPUD`). -/
abbrev oLpud2N : BitVec 64 := 276824832#64

/-- The ghost values: those of `zsCLX`, WSC's and LLQ's words, the side table's words and the second count word at
the entry. -/
structure ZsArgsLX8 extends ZsArgsLX where
  /-- WSC's words at `S + W_WSC` at the entry -/
  wscWs : List (BitVec 64)
  /-- LLQ's words at `S + W_LLQ` at the entry -/
  llqWs : List (BitVec 64)
  /-- `[S_ARENA_LIMIT_APP]` at the entry -/
  appOld : BitVec 64
  /-- the side table's words at `S + W_LPU2` at the entry -/
  lpu2Ws : List (BitVec 64)
  /-- the second count word at `S + W_LPUD + LPUD2_N` at the entry -/
  lpu2Count : BitVec 64

/-- `S_ARENA_LIMIT_APP`, the arena limit less three, written after `S_ARENA_LIMIT`. -/
abbrev oArenaLimitApp : BitVec 64 := 88#64

/-- WSC's table as an `Area` at `S`. -/
abbrev ZsArgsLX8.wsc (x : ZsArgsLX8) (S : BitVec 64) : Area := ⟨S + oWsc, x.wscWs⟩
/-- LLQ's table as an `Area` at `S`. -/
abbrev ZsArgsLX8.llq (x : ZsArgsLX8) (S : BitVec 64) : Area := ⟨S + oLlq, x.llqWs⟩
/-- The side table as an `Area` at `S`. -/
abbrev ZsArgsLX8.lpu2 (x : ZsArgsLX8) (S : BitVec 64) : Area := ⟨S + oLpu2Tbl, x.lpu2Ws⟩

/-- The memory of a call: the side table and the second count word, WSC's and LLQ's tables and
`S_ARENA_LIMIT_APP`, then the memory of `zsCLX`. -/
abbrev ZsCellsLX8 (x : ZsArgsLX8) (S : BitVec 64) : SepProp :=
  (((S + oLpu2Tbl) ↦₆₄* x.lpu2Ws) ∗ ((S + oLpud2N) ↦₆₄ x.lpu2Count)) ∗
    ((((S + oWsc) ↦₆₄* x.wscWs) ∗ ((S + oLlq) ↦₆₄* x.llqWs) ∗ ((S + oArenaLimitApp) ↦₆₄ x.appOld)) ∗
      ZsCellsLX x.toZsArgsLX S)

/-- The clauses: those of `zsCLX`, and each table as `cap_zero_words` needs it with its size. -/
def ZsArgsOKLX8 (x : ZsArgsLX8) (S : BitVec 64) : Prop :=
  ZsArgsOKLX x.toZsArgsLX S ∧ (x.wsc S).OK ∧ (x.wsc S).n = 16777216 ∧
    (x.llq S).OK ∧ (x.llq S).n = 16777216 ∧ (x.lpu2 S).OK ∧ (x.lpu2 S).n = 4194304

/-- The access facts: those of `zsCLX`, the two tables written, `S_ARENA_LIMIT_APP` written, and the side table
and the second count word written. -/
def ZsArgsAccLX8 (x : ZsArgsLX8) (S : BitVec 64) : Prop :=
  ZsArgsAccLX x.toZsArgsLX S ∧ WrOK (x.wsc S).p (x.wsc S).n ∧ WrOK (x.llq S).p (x.llq S).n ∧
    WrOK (S + oArenaLimitApp) 8 ∧ WrOK (x.lpu2 S).p (x.lpu2 S).n ∧ WrOK (S + oLpud2N) 8

def zsCLX8 : Contract ZsArgsLX8 where
  pre x t := ZsCellsLX8 x t.regs.r14.toBitVec
  args x t := ZsArgsOKLX8 x t.regs.r14.toBitVec
  acc x t := ZsArgsAccLX8 x t.regs.r14.toBitVec
  post x t s :=
    (((t.regs.r14.toBitVec + oLpu2Tbl) ↦₆₄* List.replicate x.lpu2Ws.length 0#64) ∗
      ((t.regs.r14.toBitVec + oLpud2N) ↦₆₄ 0#64)) ∗
    ((((t.regs.r14.toBitVec + oWsc) ↦₆₄* List.replicate x.wscWs.length 0#64) ∗
      ((t.regs.r14.toBitVec + oLlq) ↦₆₄* List.replicate x.llqWs.length 0#64) ∗
      ((t.regs.r14.toBitVec + oArenaLimitApp) ↦₆₄ (x.arenaEnd - 3#64))) ∗
      zsCLX.post x.toZsArgsLX t s)
  res _ t s := s.regs.rdx = t.regs.rdx ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9

end ConLecheX86.Hand.Flush.ZeroSideLX8
