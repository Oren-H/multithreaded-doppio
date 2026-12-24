import ConLecheX86.F2.Prove.F11.ViewK
import ConLecheX86.F2.Prove.F11.TwoMemos
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DepthC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.F2.Prove.Walk.Wn (NumSt)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Says)

namespace ConLecheX86.F2.Prove.F11.DepthGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.DepthGo

open_if_ns ConLecheX86.F2.Prove.F11

def DepthSays (st : Store) (e d : Nat) (r : BitVec 32) : Prop := d = 0 → r.toNat = depthP st e

def DepthQ (st : Store) (N : Nat) : BitVec 64 → BitVec 32 → Prop := Says (2 ^ 32) 65535 N (DepthSays st)

variable [XHost]

/-- **The contract of `ib_depth_go`** for the handles below `n`. -/
def depthGoC (n : Nat) : Contract KWalk where
  pre x t := (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ KWalkCells t.regs.r14.toBitVec x.lim x.c ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := x.st.WF2 ∧ ArenaOK2 x.st x.ws ∧ t.regs.rdi.toBitVec.toNat < n ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
    (x.st.viewE? t.regs.rdi.toBitVec.toNat).isSome ∧ KWalkOK (DepthQ x.st x.c.num) x
  post x t _ := ∃∗ c' : NumSt,
    ⌜KAfter (DepthQ x.st x.c.num) x.c c'⌝ ∗
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ KWalkCells t.regs.r14.toBitVec x.lim c' ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
  res x t s := s.regs.rax.toBitVec.toNat = depthP x.st t.regs.rdi.toBitVec.toNat
  ends _ t a s := GiveUpAt t a s
  acc x t := KWalkAcc x t

def TopArgs (slack : Nat) (x : KWalk) (t : MachineData) : Prop :=
  x.st.WF2 ∧ ArenaOK2 x.st x.ws ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
    (x.st.viewE? t.regs.rdi.toBitVec.toNat).isSome ∧ KDoorOK x ∧ x.lo.toNat + slack ≤ t.regs.rsp.toBitVec.toNat

def TopPost (x : KWalk) (t : MachineData) : SepProp :=
  ∃∗ c' : NumSt, ⌜KDoorAfter x.c c'⌝ ∗
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ KDoorCells t.regs.r14.toBitVec x.lim c' ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))

def depthC : Contract KWalk where
  pre x t := (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ KDoorCells t.regs.r14.toBitVec x.lim x.c ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := TopArgs 80 x t
  post x t _ := TopPost x t
  res x t s := s.regs.rax.toBitVec.toNat = depthP x.st t.regs.rdi.toBitVec.toNat
  ends _ t a s := GiveUpAt t a s
  acc x t := KWalkAcc x t

def TTopArgs (slack : Nat) (x : TWalk) (t : MachineData) : Prop :=
  x.w.st.WF2 ∧ ArenaOK2 x.w.st x.w.ws ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
    (x.w.st.viewE? t.regs.rdi.toBitVec.toNat).isSome ∧ TDoorOK x ∧ x.w.lo.toNat + slack ≤ t.regs.rsp.toBitVec.toNat

def TTopPost (x : TWalk) (t : MachineData) : SepProp :=
  ∃∗ q : NumSt × BitVec 32 × List (BitVec 64), ⌜TDoorAfter x q.1 q.2.1 q.2.2⌝ ∗
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ TWalkCells t.regs.r14.toBitVec x.w.lim q.1 q.2.1 x.wbase q.2.2 ∗
      memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat))

def depthTC : Contract TWalk where
  pre x t := (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ TWalkCells t.regs.r14.toBitVec x.w.lim x.w.c x.gen x.wbase x.mws ∗
    memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat)
  args x t := TTopArgs 80 x t
  post x t _ := TTopPost x t
  res x t s := s.regs.rax.toBitVec.toNat = depthP x.w.st t.regs.rdi.toBitVec.toNat
  ends _ t a s := GiveUpAt t a s
  acc x t := TWalkAcc x t

def walkFuelC : Contract TWalk where
  pre x t := (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ TWalkCells t.regs.r14.toBitVec x.w.lim x.w.c x.gen x.wbase x.mws ∗
    memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat)
  args x t := TTopArgs 96 x t
  post x t _ := TTopPost x t
  res x t s := s.regs.rax.toBitVec.toNat = depthP x.w.st t.regs.rdi.toBitVec.toNat + ConLecheX86.Model.Ind.fuelSlack
  ends _ t a s := GiveUpAt t a s
  acc x t := TWalkAcc x t

end ConLecheX86.F2.Prove.F11.DepthGo
