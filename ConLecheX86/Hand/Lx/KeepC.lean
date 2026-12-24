import X86WP.Mech.Conseq
import ConLecheX86.Hand.Lx.Contracts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.F2.Prove.F5c

namespace ConLecheX86.Hand.Lx

noncomputable section

variable [XHost]

/-- **`ilpXC` with the live slots of kind 0 kept.** -/
def ilpXKC (V : Tables2) : Contract (LXArgs V) :=
  { ilpXC V with
    post := fun x t s => ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32,
      ∃∗ ws' : List (BitVec 64), ∃∗ lxws' : List (BitVec 64),
      ⌜instLPWTF2 memoAlways x.st x.L.ksL x.L.vsL t.regs.rcx.toBitVec.toNat = some (s.regs.rax.toBitVec.toNat, st') ∧
        StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ StoreStep2 x.st st' x.img img' ∧
        ws'.length = aWords ∧ StampsLe gen' ws' ∧ LxOK st' x.lxb lxws' ∧ NaOK x.nmOf x.lxb lxws' ∧ LiveFrom 0 x.gen x.ws gen' ws'⌝ ∗
      (((t.regs.r14.toBitVec + oOvlN) ↦₆₄ᵣ x.ovl) ∗ LxCells t.regs.r14.toBitVec x.lxb lxws' ∗
        LPMem x.toLPArgs t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi' gen' ws') }

end

end ConLecheX86.Hand.Lx
