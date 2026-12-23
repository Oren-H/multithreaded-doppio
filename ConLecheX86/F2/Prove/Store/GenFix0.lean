import ConLecheX86.F2.Prove.Store.GenFix2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenFix0

open ConLecheX86.F2.Prove.Store.GenFix (Args)

variable [XHost]

/-- The registers a maker hands to `st_gen_fix0` for the node `v` of store `st`: `GenFix.FixRegs` without `rdx` and
`r9`; in their place the node's word 3 is 0 and is not key. -/
def FixRegs0 (st : Store) (us : List (BitVec 32)) (v : Node) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ HdrOK t.regs.rdi.toBitVec v (hdrOf st v) (st.resOf v) ∧
  NatBitOK t.regs.rdi.toBitVec v ∧ FvrW t.regs.rdi.toBitVec us v ∧
  t.regs.rsi.toBitVec = genW1 v ∧ genW3 v = 0#64 ∧
  t.regs.r8.toBitVec.toNat = v.units ∧
  genKey3 v = false

def genFix0C : Contract Args where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g
  args x t := StoreImgOK2 x.st x.img ∧ GenOKx x.st x.g ∧ PayloadOK2 x.st x.img.us ∧
    x.st.KidsOK x.v ∧ genFixed x.v = true ∧ x.v.fits = true ∧ FixRegs0 x.st x.img.us x.v t
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost2 (x.st.intern2 x.v) x.img x.g (freshW x.v) s.regs.rax.toBitVec.toNat t s
  ends _ t a s := MakerEnds t a s

end ConLecheX86.F2.Prove.Store.GenFix0
