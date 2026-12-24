import ConLecheX86.Prove.Walk.LiftGoC
import ConLecheX86.Prove.F5.InstLiftC
import ConLecheX86.M3a.Lift
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.Walk.KeyMemo
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk

namespace ConLecheX86.F2.Prove.F5.InstLift
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5

/-- The ghost values of a call of `inst_lift`. -/
structure Args (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  ws : List (BitVec 64)
  wbase : BitVec 64
  gen : BitVec 32
  lim : BitVec 64
  /-- the range cells from `top - 4k` upward -/
  cs : List (BitVec 32)
  /-- the old words at `S_ILIFT_TOP` and `S_ILIFT_K` -/
  o1 : BitVec 64
  o2 : BitVec 64
  c : Walk.Wn.NumSt

variable [XHost]

def instLiftC (V : Tables2) (m dd : Nat) : Contract (Args V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    LiftCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws ∗ Walk.Wn.NumCells t.regs.r14.toBitVec x.c ∗
    (X86WP.Heap.pointsToWords32 (ConLecheX86.Prove.F5.InstLift.rangeAt t) x.cs) ∗
    ((t.regs.r14.toBitVec + 472#64) ↦₆₄ x.o1) ∗ ((t.regs.r14.toBitVec + 480#64) ↦₆₄ x.o2) ∗ memRegion (t.regs.r14.toBitVec + 3920#64) 8
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
    x.cs.length = t.regs.rdx.toBitVec.toNat ∧ 4 * x.cs.length ≤ t.regs.rsi.toBitVec.toNat ∧
    (∀ c ∈ x.cs, (x.st.decodeE c.toNat).isSome) ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.gen x.ws ∧
    48 + m ≤ x.lim.toNat ∧ 80 ≤ t.regs.rsp.toBitVec.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 32 + m ≤ dd + x.lim.toNat) ∧
    Walk.Wn.NumOK x.c ∧ 80 ≤ dd + 16
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32,
    ∃∗ ws' : List (BitVec 64), ∃∗ n1 : BitVec 64, ∃∗ n2 : BitVec 64, ∃∗ c' : Walk.Wn.NumSt,
    ⌜instLiftWF2 memoAlways x.st t.regs.rdi.toBitVec.toNat (ConLecheX86.Prove.F5.InstLift.valsOf x.cs) t.regs.rcx.toBitVec.toNat =
        some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧ Walk.Wn.NumOK c' ∧
      ∀ k, k < 16 → k ≠ liftKind → k ≠ ConLecheX86.Prove.F5.InstLift.ilKind → LiveFrom k x.gen x.ws gen' ws'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      LiftCells t.regs.r14.toBitVec x.lim gen' x.wbase ws' ∗ Walk.Wn.NumCells t.regs.r14.toBitVec c' ∗
      (X86WP.Heap.pointsToWords32 (ConLecheX86.Prove.F5.InstLift.rangeAt t) x.cs) ∗
      ((t.regs.r14.toBitVec + 472#64) ↦₆₄ n1) ∗ ((t.regs.r14.toBitVec + 480#64) ↦₆₄ n2) ∗ memRegion (t.regs.r14.toBitVec + 3920#64) 8)
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    (WrOK x.wbase (8 * aWords) ∧ Walk.Wn.NumAcc t.regs.r14.toBitVec) ∧ RdOK (ConLecheX86.Prove.F5.InstLift.rangeAt t) (4 * x.cs.length) ∧
    WrOK (t.regs.r14.toBitVec + 472#64) 16

end ConLecheX86.F2.Prove.F5.InstLift
