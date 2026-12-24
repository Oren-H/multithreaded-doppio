import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.ViewK
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
namespace ConLecheX86.F2.Prove.F11.G0
open_if_ns ConLecheX86.Prove.F11.G0
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0

variable [XHost]

structure FArgs (σ : Type) where
  s : σ
  img : StoreImg2
  lim : BitVec 64
  c : ConLecheX86.F2.Prove.Walk.Wn.NumSt
  lo : BitVec 64

def fvarRangeC (σ : Type) [IndCtx σ] : Contract (FArgs σ) where
  pre x t := Arena t.regs.r15.toBitVec x.img ∗ ConLecheX86.F2.Prove.F11.KDoorCells t.regs.r14.toBitVec x.lim x.c ∗
    ConLecheX86.Prove.F11.G0.StackMem x.lo t
  args x t := ArenaR (IndCtx.store x.s) x.img ∧
    ((IndCtx.store x.s).viewE? (t.regs.rdi.toBitVec.toNat % 2 ^ 32)).isSome ∧
    ConLecheX86.F2.Prove.Walk.Wn.NumOK x.c ∧
    x.lo.toNat + 112 ≤ t.regs.rsp.toBitVec.toNat ∧ x.lo.toNat + 48 ≤ x.lim.toNat
  post x t _ := ∃∗ c' : ConLecheX86.F2.Prove.Walk.Wn.NumSt, ⌜ConLecheX86.F2.Prove.F11.KDoorAfter x.c c'⌝ ∗
      (Arena t.regs.r15.toBitVec x.img ∗ ConLecheX86.F2.Prove.F11.KDoorCells t.regs.r14.toBitVec x.lim c' ∗ ConLecheX86.Prove.F11.G0.StackMem x.lo t)
  res x t s := ∃ r, fvarB coreWalkFuel (t.regs.rdi.toBitVec.toNat % 2 ^ 32) x.s = .ok (r, x.s) ∧
    s.regs.rax.toBitVec.toNat = r
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := ArenaAcc t.regs.r15.toBitVec x.img ∧ WrOK t.regs.r14.toBitVec 4096 ∧
    ConLecheX86.F2.Prove.Walk.Wn.NumAcc t.regs.r14.toBitVec ∧ StackArea x.lo t.regs.rsp.toBitVec

end ConLecheX86.F2.Prove.F11.G0
