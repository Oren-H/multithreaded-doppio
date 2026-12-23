import ConLecheX86.F2.Prove.F10.PrepC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.Prove.F1 (GiveUpAt)
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.F2.Prove.F10.Prep

namespace ConLecheX86.F2.Prove.F10.PrepC16

variable [XHost]

/-- **The contract of `pr_prepare`** over the hoist view `H`: M5's `prepH st pre ds` returns the records of
the order `ord` that ORDER holds at the return (`S_ORDER_N = |ord|`); the store, DECL and BLOCK as they were. -/
def prPrepC (H : HoistSpec) : Contract (Args H) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
    (DeclCells t.regs.r14.toBitVec x.d ∗ (OrderCells t.regs.r14.toBitVec x.o ∗ H.cells t.regs.r14.toBitVec x.hi))
  args x _ := StoreImgOK2 x.st x.img ∧ DeclsOK (x.pre ++ x.ds) x.d ∧ x.pre.size = 5 ∧
    keysH x.pre.toList = .ok x.keys ∧ KeyFlags x.img.us x.keys x.ds ∧
    (x.d.cap ≤ x.o.cells.length ∧ x.d.cap ≤ 2 ^ 28) ∧
    H.needs x.st x.img (x.pre ++ x.ds) x.d x.hi
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ DeclAcc t.regs.r14.toBitVec x.d ∧
    OrderAcc x.o ∧ H.acc t.regs.r14.toBitVec x.hi
  post x t _ := ∃∗ ord : List Nat, ∃∗ hi' : H.Img,
    ⌜prepH x.st x.pre x.ds = .ok (ofOrder (x.pre ++ x.ds) ord) ∧ (∀ c ∈ ord, c < (x.pre ++ x.ds).size) ∧
      H.acc t.regs.r14.toBitVec hi'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      (DeclCells t.regs.r14.toBitVec x.d ∗
        (OrderCells t.regs.r14.toBitVec ⟨x.o.ob, ord.length, ord.map (BitVec.ofNat 32) ++ x.o.cells.drop ord.length⟩ ∗
          H.cells t.regs.r14.toBitVec hi')))
  ends _ t a s := GiveUpAt t a s

end ConLecheX86.F2.Prove.F10.PrepC16
