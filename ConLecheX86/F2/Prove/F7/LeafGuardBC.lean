import ConLecheX86.Prove.F7.LeafModel
import ConLecheX86.Prove.Store.Views
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.Walk.Wrap
import X86WP.Mech.Contract
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F7.LeafGuardBCode
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.LeafGuardC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafB
open_if_ns ConLecheX86.Prove.F7.IotaB.Leaf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB ConLecheX86.Prove.F7.IotaB.Leaf

/-! ## The cells -/

structure GoArgs where
  st : Store
  img : StoreImg2
  lim : BitVec 64
  gen : BitVec 32
  wbase : BitVec 64
  mws : List (BitVec 64)
  lo : BitVec 64
  /-- leaves that are known already: in the collecting walk they need not be collected -/
  A : List Handle
  m : Bool
  b : Blk
  e : Handle

def GoMem (x : GoArgs) (B S sb r : BitVec 64) (ws : List (BitVec 64)) (b : Blk) : SepProp :=
  (X86WP.Heap.pointsToWords32 B x.img.us) ∗ ConLecheX86.Prove.F7.IotaB.Leaf.WalkCells S x.lim x.gen x.wbase ws ∗ ConLecheX86.Prove.F7.IotaB.Leaf.BlkCells sb x.m b ∗ memRegion x.lo (r.toNat - x.lo.toNat)

/-- What `leaf_go(e)` leaves: the block `b'` and the area `ws'`. -/
def GoPost (x : GoArgs) (b' : Blk) (ws' : List (BitVec 64)) : Prop :=
  BlkOK x.m b' ∧ ConLecheX86.Prove.F7.IotaB.Leaf.Grows x.m x.b b' (Lf x.st x.e) ∧ Done x.A x.m b' (Lf x.st x.e) ∧ ws'.length = aWords ∧
    StampsLe x.gen ws' ∧ DeadExcept leafKind x.gen ws' ∧ MemoLE x.st x.A x.m b' x.gen ws' x.e ∧
    KeepAbove x.gen x.mws ws' x.e

variable [XHost]

def leafGoC (N : Nat) : Contract GoArgs where
  pre x t := GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec x.mws x.b
  args x t := t.regs.rdi.toBitVec.toNat = x.e ∧ x.e < N ∧ StoreImgOK2 x.st x.img ∧ (x.st.decodeE x.e).isSome ∧
    BlkOK x.m x.b ∧ x.mws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.gen x.mws ∧
    DeadExcept leafKind x.gen x.mws ∧ MemoLE x.st x.A x.m x.b x.gen x.mws x.e ∧ x.lo.toNat + 32 ≤ x.lim.toNat ∧
    t.regs.r10.toBitVec = x.wbase ∧ BitVec.setWidth 32 t.regs.r11.toBitVec = x.gen ∧ x.m = false
  post x t s := ∃∗ r : Blk × List (BitVec 64), ⌜GoPost x r.1 r.2⌝ ∗
    GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec r.2 r.1
  res _ t s := s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK t.regs.r15.toBitVec (4 * x.img.us.length) ∧ RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧
    RdOK (t.regs.r14.toBitVec + 532#64) 4 ∧ RdOK (t.regs.r14.toBitVec + 928#64) 8 ∧ WrOK x.wbase (8 * aWords) ∧
    WrOK t.regs.rbp.toBitVec 4120 ∧ StackArea x.lo t.regs.rsp.toBitVec

def leafMarkC (N : Nat) : Contract GoArgs where
  pre := (leafGoC N).pre
  args x t := t.regs.rdi.toBitVec.toNat = x.e ∧ x.e < N ∧ StoreImgOK2 x.st x.img ∧ (x.st.decodeE x.e).isSome ∧
    BlkOK x.m x.b ∧ x.mws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.gen x.mws ∧
    DeadExcept leafKind x.gen x.mws ∧ MemoLE x.st x.A x.m x.b x.gen x.mws x.e ∧ x.lo.toNat + 32 ≤ x.lim.toNat ∧
    t.regs.r10.toBitVec = x.wbase ∧ BitVec.setWidth 32 t.regs.r11.toBitVec = x.gen ∧ x.m = true ∧ t.regs.r8.toBitVec.toNat = x.b.c ∧ 0 < x.b.c
  post x t s := ∃∗ r : Blk × List (BitVec 64), ⌜GoPost x r.1 r.2 ∧ s.regs.r8.toBitVec.toNat = r.1.c⌝ ∗
    GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec r.2 r.1
  res := (leafGoC N).res
  ends _ t a s := GiveUpAt t a s
  acc := (leafGoC N).acc

structure GuardArgs where
  st : Store
  img : StoreImg2
  lim : BitVec 64
  gen : BitVec 32
  wbase : BitVec 64
  mws : List (BitVec 64)
  lo : BitVec 64

def GuardMem (x : GuardArgs) (B S r : BitVec 64) (gen : BitVec 32) (ws : List (BitVec 64)) : SepProp :=
  (X86WP.Heap.pointsToWords32 B x.img.us) ∗ ConLecheX86.Prove.F7.IotaB.Leaf.WalkCells S x.lim gen x.wbase ws ∗ memRegion x.lo (r.toNat - x.lo.toNat)

/-- What `leaf_guard(fab, base)` leaves: the answer `v`, the generation `gen'` and the area `ws'`. -/
def GuardPost (x : GuardArgs) (fab base : Handle) (rax : BitVec 64) (v : Bool) (gen' : BitVec 32)
    (ws' : List (BitVec 64)) : Prop :=
  leafGuardS x.st fab base = some v ∧ rax.toNat = v.toNat ∧ ws'.length = aWords ∧ StampsLe gen' ws' ∧
    (∀ k, k < 16 → k ≠ leafKind → LiveFrom k x.gen x.mws gen' ws') ∧
    ((gen' = x.gen ∧ ws' = x.mws) ∨ DeadExcept leafKind gen' ws')

def leafGuardNC : Contract GuardArgs where
  pre x t := GuardMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.gen x.mws
  args x t := StoreImgOK2 x.st x.img ∧ (x.st.viewE? t.regs.rdi.toBitVec.toNat).isSome ∧
    (x.st.viewE? t.regs.rsi.toBitVec.toNat).isSome ∧ x.mws.length = aWords ∧ StampsLe x.gen x.mws ∧
    x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ x.lo.toNat + 32 ≤ x.lim.toNat
  post x t s := ∃∗ r : Bool × BitVec 32 × List (BitVec 64),
    ⌜GuardPost x t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat s.regs.rax.toBitVec r.1 r.2.1 r.2.2⌝ ∗
    GuardMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec r.2.1 r.2.2
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK t.regs.r15.toBitVec (4 * x.img.us.length) ∧ RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧
    WrOK (t.regs.r14.toBitVec + 532#64) 4 ∧ RdOK (t.regs.r14.toBitVec + 928#64) 8 ∧ WrOK x.wbase (8 * aWords) ∧
    StackArea x.lo t.regs.rsp.toBitVec

end ConLecheX86.F2.Prove.F7.IotaB.LeafB
