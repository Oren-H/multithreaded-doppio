import ConLecheX86.Prove.Cap16.ZeroSide.DefsJ

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.Cap16.ZeroSide

namespace ConLecheX86.F2.Flush.ZeroSide

variable [XHost]

/-! ## The six new state-word offsets -/

/-- `S_T2M_BASE`: T2M's slot 0. -/
abbrev oT2mBase : BitVec 64 := 1496#64
/-- `S_T2M_MASK`: `(cap - 1) * 8`. -/
abbrev oT2mMask : BitVec 64 := 1504#64
/-- `S_T2M_COUNT`, written. -/
abbrev oT2mCount : BitVec 64 := 1520#64
/-- `S_T1M_BASE`: T1M's slot 0. -/
abbrev oT1mBase : BitVec 64 := 1536#64
/-- `S_T1M_MASK`: `(cap - 1) * 8`. -/
abbrev oT1mMask : BitVec 64 := 1544#64
abbrev oT1mCount : BitVec 64 := 1560#64

/-! ## The ghost values -/

structure ZsArgsF2 extends ZsArgsJ where
  t2m : Area
  t1m : Area
  t2mMask : BitVec 64
  t1mMask : BitVec 64
  /-- `[S_T2M_COUNT]` at the entry. -/
  t2mCount : BitVec 64
  /-- `[S_T1M_COUNT]` at the entry. -/
  t1mCount : BitVec 64

/-- The four state words the added instructions READ, with their values. -/
abbrev ZsArgsF2.roWordsF2 (x : ZsArgsF2) (S : BitVec 64) : SepProp :=
  ((S + oT2mBase) ↦₆₄ x.t2m.p) ∗ ((S + oT2mMask) ↦₆₄ x.t2mMask) ∗
  ((S + oT1mBase) ↦₆₄ x.t1m.p) ∗ ((S + oT1mMask) ↦₆₄ x.t1mMask)

/-- The two state words the added instructions WRITE, with their entry values. -/
abbrev ZsArgsF2.wrWordsF2 (x : ZsArgsF2) (S : BitVec 64) : SepProp :=
  ((S + oT1mCount) ↦₆₄ x.t1mCount) ∗ ((S + oT2mCount) ↦₆₄ x.t2mCount)

abbrev ZsArgsF2.wrWordsF2' (_x : ZsArgsF2) (S : BitVec 64) : SepProp :=
  ((S + oT1mCount) ↦₆₄ 0#64) ∗ ((S + oT2mCount) ↦₆₄ 0#64)

abbrev ZsCellsF2 (x : ZsArgsF2) (S : BitVec 64) : SepProp :=
  (x.t2m.cells ∗ x.t1m.cells ∗ x.roWordsF2 S ∗ x.wrWordsF2 S) ∗ ZsCellsJ x.toZsArgsJ S

def ZsArgsOKF2 (x : ZsArgsF2) : Prop :=
  ZsArgsOKJ x.toZsArgsJ ∧ x.t2m.OK ∧ x.t1m.OK ∧
  (x.t2mMask + 8#64).toNat = x.t2m.n ∧ (x.t1mMask + 8#64).toNat = x.t1m.n

def ZsArgsAccF2 (x : ZsArgsF2) (S : BitVec 64) : Prop :=
  ZsArgsAccJ x.toZsArgsJ S ∧
  WrOK x.t2m.p x.t2m.n ∧ WrOK x.t1m.p x.t1m.n ∧
  RdOK (S + oT2mBase) 8 ∧ RdOK (S + oT2mMask) 8 ∧ RdOK (S + oT1mBase) 8 ∧ RdOK (S + oT1mMask) 8 ∧
  WrOK (S + oT1mCount) 8 ∧ WrOK (S + oT2mCount) 8

def zsCF2 : Contract ZsArgsF2 where
  pre x t := ZsCellsF2 x t.regs.r14.toBitVec
  args x _ := ZsArgsOKF2 x
  acc x t := ZsArgsAccF2 x t.regs.r14.toBitVec
  post x t s :=
    (x.t2m.zeroed ∗ x.t1m.zeroed ∗ x.roWordsF2 t.regs.r14.toBitVec ∗ x.wrWordsF2' t.regs.r14.toBitVec) ∗
      zsCJ.post x.toZsArgsJ t s
  res _ t s := s.regs.rdx = t.regs.rdx ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9

end ConLecheX86.F2.Flush.ZeroSide
