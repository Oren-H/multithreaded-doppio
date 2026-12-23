import ConLecheX86.Prove.Cap16.ZeroSide.Defs

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

namespace ConLecheX86.Prove.Cap16.ZeroSide

variable [XHost]

/-! ## The three new state-word offsets and the LBV constant -/

/-- `S_LOCAL_BASE`: T15's first byte. -/
abbrev oLocalBase : BitVec 64 := 1480#64

/-- `S_LOCAL_MASK`: `(sets - 1) << EL_LG_PAIR` for T15. -/
abbrev oLocalMask : BitVec 64 := 656#64

/-- `S_LBV_BASE`: LBV's first byte. -/
abbrev oLbvBase : BitVec 64 := 1488#64

/-- `C_LBV_BYTES`: LBV's size, the immediate the text moves into `esi`. -/
abbrev cLbvBytes : Nat := 67108864

/-! ## The ghost values -/

structure ZsArgsJ extends ZsArgs where
  t15 : Area
  lbv : Area
  localMask : BitVec 64

/-- The three state words the nine added instructions READ, with their values. -/
abbrev ZsArgsJ.roWordsJ (x : ZsArgsJ) (S : BitVec 64) : SepProp :=
  ((S + oLocalBase) ↦₆₄ x.t15.p) ∗ ((S + oLocalMask) ↦₆₄ x.localMask) ∗
  ((S + oLbvBase) ↦₆₄ x.lbv.p)

abbrev ZsCellsJ (x : ZsArgsJ) (S : BitVec 64) : SepProp :=
  (x.t15.cells ∗ x.lbv.cells ∗ x.roWordsJ S) ∗ ZsCells x.toZsArgs S

def ZsArgsOKJ (x : ZsArgsJ) : Prop :=
  x.xmap.OK ∧ x.xrec.OK ∧ x.pair.OK ∧ x.rulet.OK ∧ x.leqv.OK ∧ x.inst.OK ∧
  x.t15.OK ∧ x.lbv.OK ∧
  x.warea.length = ConLecheX86.Prove.Walk.aWords ∧
  x.wbase.toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64 ∧
  (((x.xmapMask >>> 3) + 1#64) <<< 3).toNat = x.xmap.n ∧
  (x.xrecLimit <<< 5).toNat = x.xrec.n ∧
  (((x.pairMask >>> 5) + 1#64) <<< 5).toNat = x.pair.n ∧
  (((x.ruletMask >>> 4) + 1#64) <<< 4).toNat = x.rulet.n ∧
  (((x.leqvMask >>> 4) + 1#64) <<< 4).toNat = x.leqv.n ∧
  (((x.instMask >>> 4) + 1#64) <<< 4).toNat = x.inst.n ∧
  (((x.localMask >>> 5) + 1#64) <<< 5).toNat = x.t15.n ∧
  x.lbv.n = cLbvBytes

def ZsArgsAccJ (x : ZsArgsJ) (S : BitVec 64) : Prop :=
  ZsArgsAcc x.toZsArgs S ∧
  WrOK x.t15.p x.t15.n ∧ WrOK x.lbv.p x.lbv.n ∧
  RdOK (S + oLocalBase) 8 ∧ RdOK (S + oLocalMask) 8 ∧ RdOK (S + oLbvBase) 8

def zsCJ : Contract ZsArgsJ where
  pre x t := ZsCellsJ x t.regs.r14.toBitVec
  args x _ := ZsArgsOKJ x
  acc x t := ZsArgsAccJ x t.regs.r14.toBitVec
  post x t s :=
    (x.t15.zeroed ∗ x.lbv.zeroed ∗ x.roWordsJ t.regs.r14.toBitVec) ∗ zsC.post x.toZsArgs t s
  res _ t s := s.regs.rdx = t.regs.rdx ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9

end ConLecheX86.Prove.Cap16.ZeroSide

/-! ## The axioms of what this file adds -/
