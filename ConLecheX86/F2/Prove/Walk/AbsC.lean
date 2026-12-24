import ConLecheX86.F2.Prove.Walk.LiftGoC
import ConLecheX86.F2.Prove.Walk.KeyMemo
import ConLecheX86.M3a.Abstract
import ConLecheX86.Prove.Walk.AbsC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

variable [XHost]

structure AbdArgs (V : Tables2) extends LooseArgs V where
  nst : Wn.NumSt

/-- **The contract of `abs_range`** (`rdi` = e, `rsi` = d, `rdx` = k, `rcx` = c, all 64-bit) at the reservation
`dd + 16` (`dd` is `abs_go`'s), the makers' reservation `m`. -/
def walkAbsRangeC (V : Tables2) (m dd : Nat) : Contract (AbdArgs V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    LiftCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws ∗ Wn.NumCells t.regs.r14.toBitVec x.nst ∗ memRegion (t.regs.r14.toBitVec + 3920#64) 8
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.gen x.ws ∧
    48 + m ≤ x.lim.toNat ∧ 80 ≤ t.regs.rsp.toBitVec.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 32 + m ≤ dd + x.lim.toNat) ∧ Wn.NumOK x.nst ∧ 112 ≤ dd + 16
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32,
    ∃∗ ws' : List (BitVec 64), ∃∗ nst' : Wn.NumSt,
    ⌜absRangeWF2 memoAlways x.st t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat
        t.regs.rcx.toBitVec.toNat = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧
      (∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws gen' ws') ∧ Wn.NumOK nst'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      LiftCells t.regs.r14.toBitVec x.lim gen' x.wbase ws' ∗ Wn.NumCells t.regs.r14.toBitVec nst' ∗ memRegion (t.regs.r14.toBitVec + 3920#64) 8)
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK x.wbase (8 * aWords) ∧ Wn.NumAcc t.regs.r14.toBitVec

/-- **The contract of `abs1`** (`rdi` = e, `rsi` = d, `rdx` = c, all 64-bit) at the reservation `dd + 32` (`dd` is
`abs_go`'s), the makers' reservation `m`. -/
def walkAbs1C (V : Tables2) (m dd : Nat) : Contract (AbdArgs V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    LiftCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws ∗ Wn.NumCells t.regs.r14.toBitVec x.nst ∗ memRegion (t.regs.r14.toBitVec + 3920#64) 8
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.gen x.ws ∧
    48 + m ≤ x.lim.toNat ∧ 96 ≤ t.regs.rsp.toBitVec.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 16 + m ≤ dd + x.lim.toNat) ∧ Wn.NumOK x.nst ∧ 128 ≤ dd + 32
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32,
    ∃∗ ws' : List (BitVec 64), ∃∗ nst' : Wn.NumSt,
    ⌜abs1WF2 memoAlways x.st t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat =
        some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧
      (∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws gen' ws') ∧ Wn.NumOK nst'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      LiftCells t.regs.r14.toBitVec x.lim gen' x.wbase ws' ∗ Wn.NumCells t.regs.r14.toBitVec nst' ∗ memRegion (t.regs.r14.toBitVec + 3920#64) 8)
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK x.wbase (8 * aWords) ∧ Wn.NumAcc t.regs.r14.toBitVec

end ConLecheX86.F2.Prove.Walk
