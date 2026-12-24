import ConLecheX86.Prove.Nat.Make
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Store.BigNatPlace

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Nat.Make

open ConLecheX86

structure Args where
  st : Store
  img : StoreImg2
  g : GenImg
  ls : List (BitVec 64)
  lr : BitVec 64

variable [XHost]

/-- **The contract of `nat_make`, second form**: the handle of the literal `natOfWords ls` (`mkNatLitC2`, the image
of M1's `mkNatLit`), the store grown, the pad at `Node.litPad`, the limbs lent read-only; or the one give-up form. -/
def makeC : Contract Args where
  pre x t := ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗
    LitCell t.regs.r14.toBitVec x.lr) ∗ (t.regs.rdi.toBitVec ↦₆₄ᵣ* x.ls)
  args x t := GenImgsOK2 x.st x.img x.g ∧ LitResOK x.st x.lr ∧ t.regs.rsi.toBitVec.toNat = x.ls.length
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g ∧
    RdOK t.regs.rdi.toBitVec (8 * x.ls.length)
  post x t s := (GenMadePost2 (x.st.mkNatLitC2 (natOfWords x.ls)) x.img x.g [2]
      (ConLecheX86.F2.Prove.Nat.Node.litPad x.img (natOfWords x.ls) s) t s ∗
    LitCell t.regs.r14.toBitVec x.lr) ∗ (t.regs.rdi.toBitVec ↦₆₄ᵣ* x.ls)
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s

/-- **The contract of `nat_make` for limbs that stand in their place**: the same value, post and
ends as `makeC`; no cells beside the store's. The limbs are the arena's words from unit `limb0 img` on, and `rdi` is that
unit's address (`MkBigNat.InPlace`: address, room, words). -/
def makePlacedC : Contract Args where
  pre x t := (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗
    LitCell t.regs.r14.toBitVec x.lr
  args x t := GenImgsOK2 x.st x.img x.g ∧ LitResOK x.st x.lr ∧ t.regs.rsi.toBitVec.toNat = x.ls.length ∧
    ConLecheX86.F2.Prove.Store.MkBigNat.InPlace x.img x.ls t.regs.r15.toBitVec t.regs.rdi.toBitVec
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g
  post x t s := GenMadePost2 (x.st.mkNatLitC2 (natOfWords x.ls)) x.img x.g [2]
      (ConLecheX86.F2.Prove.Nat.Node.litPad x.img (natOfWords x.ls) s) t s ∗ LitCell t.regs.r14.toBitVec x.lr
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s

end ConLecheX86.F2.Prove.Nat.Make
