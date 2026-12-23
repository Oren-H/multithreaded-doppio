import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkLListRO
open_if_ns ConLecheX86.Prove.Store.MkLListRO ConLecheX86.Prove.Store ConLecheX86.Prove

variable [XHost]

def mkLListCR : Contract ConLecheX86.F2.Prove.Store.MkLList.Args where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g ∗
    (t.regs.rdi.toBitVec ↦₃₂ᵣ* x.hs)
  args x t := GenImgsOK2 x.st x.img x.g ∧ (∀ h ∈ x.hs, (x.st.decodeL h.toNat).isSome) ∧
    t.regs.rsi.toBitVec.toNat = x.hs.length
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g ∧
    RdOK t.regs.rdi.toBitVec (4 * x.hs.length)
  post x t s := GenMadePost2 (x.st.internLsC2 (x.hs.map (·.toNat))) x.img x.g []
      (placeU x.img.top (.ls (x.hs.map (·.toNat)))) t s ∗ (t.regs.rdi.toBitVec ↦₃₂ᵣ* x.hs)
  ends _ t a s := MakerEnds t a s

theorem mkLListCR_pre (x : ConLecheX86.F2.Prove.Store.MkLList.Args) (t : MachineData) :
    mkLListCR.pre x t = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      GenCells t.regs.r14.toBitVec x.g ∗ (t.regs.rdi.toBitVec ↦₃₂ᵣ* x.hs)) := rfl

end ConLecheX86.F2.Prove.Store.MkLListRO
