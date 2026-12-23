import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86Text.Pa1
import X86WP.Loop.Tactic
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.GenMade2
import ConLecheX86.F2.Prove.Store.GenVar2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenFix

variable [XHost]

def FixRegs (st : Store) (us : List (BitVec 32)) (v : Node) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ HdrOK t.regs.rdi.toBitVec v (hdrOf st v) (st.resOf v) ∧
  NatBitOK t.regs.rdi.toBitVec v ∧ FvrW t.regs.rdi.toBitVec us v ∧
  t.regs.rsi.toBitVec = genW1 v ∧ t.regs.rdx.toBitVec = genW3 v ∧
  t.regs.r8.toBitVec.toNat = v.units ∧
  t.regs.r9.toBitVec = (if genKey3 v then BitVec.allOnes 64 else 0#64)

def genFixC : Contract Args where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x t := StoreImgOK2 x.st x.img ∧ GenOKx x.st x.g ∧ PayloadOK2 x.st x.img.us ∧
    x.st.KidsOK x.v ∧ x.v.entered = true ∧ x.v.fits = true ∧ FixRegs x.st x.img.us x.v t
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost2 (x.st.intern2 x.v) x.img x.g (freshW x.v) s.regs.rax.toBitVec.toNat t s
  ends _ t a s := MakerEnds t a s

end ConLecheX86.F2.Prove.Store.GenFix
