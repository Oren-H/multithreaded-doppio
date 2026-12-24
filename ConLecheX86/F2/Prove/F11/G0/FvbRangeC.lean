import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
namespace ConLecheX86.F2.Prove.F11.G0
open_if_ns ConLecheX86.Prove.F11.G0
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0

variable [XHost]

structure FbArgs (σ : Type) where
  s : σ
  img : StoreImg2
  lim : BitVec 64
  gen : BitVec 32
  wbase : BitVec 64
  mws : List (BitVec 64)
  lo : BitVec 64

def fvarRangeBC (σ : Type) [IndCtx σ] : Contract (FbArgs σ) where
  pre x t := Arena t.regs.r15.toBitVec x.img ∗ ConLecheX86.Prove.F11.WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.mws ∗
    ConLecheX86.Prove.F11.G0.StackMem x.lo t
  args x t := ArenaR (IndCtx.store x.s) x.img ∧
    ((IndCtx.store x.s).viewE? (t.regs.rdi.toBitVec.toNat % 2 ^ 32)).isSome ∧
    x.mws.length = aWords ∧ StampsLe x.gen x.mws ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧
    x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat ∧ x.lo.toNat + 48 ≤ x.lim.toNat
  post x t _ := ∃∗ gen' : BitVec 32, ∃∗ mws' : List (BitVec 64),
    ⌜mws'.length = aWords ∧ StampsLe gen' mws'⌝ ∗
      (Arena t.regs.r15.toBitVec x.img ∗ ConLecheX86.Prove.F11.WalkCells t.regs.r14.toBitVec x.lim gen' x.wbase mws' ∗ ConLecheX86.Prove.F11.G0.StackMem x.lo t)
  res x t s := ∃ r, fvarB coreWalkFuel (t.regs.rdi.toBitVec.toNat % 2 ^ 32) x.s = .ok (r, x.s) ∧
    s.regs.rax.toBitVec.toNat = r
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := ArenaAcc t.regs.r15.toBitVec x.img ∧ RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧
    WrOK (t.regs.r14.toBitVec + 532#64) 4 ∧ RdOK (t.regs.r14.toBitVec + 928#64) 8 ∧ WrOK x.wbase (8 * aWords) ∧
    StackArea x.lo t.regs.rsp.toBitVec

end ConLecheX86.F2.Prove.F11.G0
