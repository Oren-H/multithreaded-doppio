import X86WP.Mech.Contract
import ConLecheX86.F2.Prove.F11.ViewK
import ConLecheX86.F2.Prove.F11.TwoMemos
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.Prove.F11.NestOccForms
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Says)

namespace ConLecheX86.F2.Prove.F11.NestOccGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open_if_ns ConLecheX86.F2.Prove.F11

structure NArgs where
  w : KWalk
  p : BitVec 64
  as : List (BitVec 32)
  flo : BitVec 64
  fhi : BitVec 64

/-- The memo-free value of the walk at `h`. -/
abbrev noccV (x : NArgs) (h : Nat) : Bool := noccP x.w.st (IbList.hs x.as) x.flo.toNat x.fhi.toNat h

def NoccP (x : NArgs) (e d : Nat) (r : BitVec 32) : Prop := d = 0 → r = if noccV x e then 2#32 else 1#32

abbrev noccQ (x : NArgs) : BitVec 64 → BitVec 32 → Prop := Says (2 ^ 32) 65535 x.w.c.num (NoccP x)

variable [XHost]

/-- **The contract of `ib_nest_occ_go`** for the handles below `n`. -/
def noccGoC (n : Nat) : Contract NArgs where
  pre x t := (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ (x.p ↦₃₂ᵣ* x.as) ∗
    KWalkCells t.regs.r14.toBitVec x.w.lim x.w.c ∗
    memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat)
  args x t := x.w.st.WF2 ∧ ArenaOK2 x.w.st x.w.ws ∧ t.regs.rdi.toBitVec.toNat < n ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (x.w.st.viewE? t.regs.rdi.toBitVec.toNat).isSome ∧
    KWalkOK (noccQ x) x.w ∧
    t.regs.rbx.toBitVec = x.p ∧ t.regs.rbp.toBitVec = BitVec.ofNat 64 x.as.length ∧ x.as.length < 2 ^ 60 ∧
    t.regs.r12.toBitVec = x.flo ∧ t.regs.r13.toBitVec = x.fhi
  post x t _ := ∃∗ c' : NumSt,
    ⌜KAfter (noccQ x) x.w.c c'⌝ ∗
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ (x.p ↦₃₂ᵣ* x.as) ∗
      KWalkCells t.regs.r14.toBitVec x.w.lim c' ∗
      memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat))
  res x t s := s.regs.rax.toBitVec = if noccV x t.regs.rdi.toBitVec.toNat then 1#64 else 0#64
  ends _ t a s := GiveUpAt t a s
  acc x t := KWalkAcc x.w t ∧ RdOK x.p (4 * x.as.length)

end ConLecheX86.F2.Prove.F11.NestOccGo

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open ConLecheX86.F2.Prove.F11.NestOccGo

structure NestOccNArgs where
  w : KWalk
  nA : BitVec 64
  names : List Handle

variable [XHost]

def nestOccNK : Contract NestOccNArgs where
  pre x t := (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ HsRO x.nA x.names ∗
    KDoorCells t.regs.r14.toBitVec x.w.lim x.w.c ∗
    memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat)
  args x t := x.w.st.WF2 ∧ ArenaOK2 x.w.st x.w.ws ∧
    t.regs.rdi.toBitVec = x.nA ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.names.length ∧ x.names.length < 2 ^ 60 ∧
    (x.w.st.viewE? (t.regs.r8.toBitVec.setWidth 32).toNat).isSome ∧
    KDoorOK x.w ∧ x.w.lo.toNat + 96 ≤ t.regs.rsp.toBitVec.toNat
  post x t _ := ∃∗ c' : NumSt,
    ⌜KDoorAfter x.w.c c'⌝ ∗
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ HsRO x.nA x.names ∗
      KDoorCells t.regs.r14.toBitVec x.w.lim c' ∗
      memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat))
  res x t s := s.regs.rax.toBitVec =
    if noccP x.w.st x.names t.regs.rdx.toBitVec.toNat t.regs.rcx.toBitVec.toNat
        (t.regs.r8.toBitVec.setWidth 32).toNat then 1#64 else 0#64
  ends _ t a s := GiveUpAt t a s
  acc x t := KWalkAcc x.w t

structure NestOccArgs where
  w : TWalk
  nA : BitVec 64
  names : List Handle

def nestOccK : Contract NestOccArgs where
  pre x t := (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.w.ws) ∗ HsRO x.nA x.names ∗
    TWalkCells t.regs.r14.toBitVec x.w.w.lim x.w.w.c x.w.gen x.w.wbase x.w.mws ∗
    memRegion x.w.w.lo (t.regs.rsp.toBitVec.toNat - x.w.w.lo.toNat)
  args x t := x.w.w.st.WF2 ∧ ArenaOK2 x.w.w.st x.w.w.ws ∧
    t.regs.rdi.toBitVec = x.nA ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.names.length ∧ x.names.length < 2 ^ 60 ∧
    (x.w.w.st.viewE? (t.regs.r8.toBitVec.setWidth 32).toNat).isSome ∧
    TDoorOK x.w ∧ x.w.w.lo.toNat + 96 ≤ t.regs.rsp.toBitVec.toNat
  post x t _ := ∃∗ q : NumSt × BitVec 32 × List (BitVec 64),
    ⌜TDoorAfter x.w q.1 q.2.1 q.2.2⌝ ∗
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.w.ws) ∗ HsRO x.nA x.names ∗
      TWalkCells t.regs.r14.toBitVec x.w.w.lim q.1 q.2.1 x.w.wbase q.2.2 ∗
      memRegion x.w.w.lo (t.regs.rsp.toBitVec.toNat - x.w.w.lo.toNat))
  res x t s := s.regs.rax.toBitVec =
    if noccP x.w.w.st x.names t.regs.rdx.toBitVec.toNat t.regs.rcx.toBitVec.toNat
        (t.regs.r8.toBitVec.setWidth 32).toNat then 1#64 else 0#64
  ends _ t a s := GiveUpAt t a s
  acc x t := TWalkAcc x.w t

end ConLecheX86.F2.Prove.F11
