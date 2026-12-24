import ConLecheX86.Prove.F10.PartTwinC
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.Lines hiding lineStep headStep linesM streamM
open ConLecheX86.F2.Prove.F1.Lines (lineStep headStep linesM streamM)
open ConLecheX86.Prove.Twin (IdKeep)
open ConLecheX86.Prove.F1.Apply (IdImg IdCells IdAcc)
open ConLecheX86.Prove.F1 ConLecheX86.Prove.F10

namespace ConLecheX86.F2.Prove.Twin
open_if_ns ConLecheX86.Prove.Twin

section Makers

variable [XHost] {V : Tables2} {R : Type}

/-! ## 1. The three maker contracts' twins -/

def applyCT (V : Tables2) (entry : PState → Nat → R → Except Exit PState)
    (regs : R → MachineData → Prop) : Contract (Args V R) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
    (V.cells t.regs.r14.toBitVec x.vi ∗ IdCells t.regs.r14.toBitVec x.ids)
  args x t := ImgOK x.p x.img x.ids ∧ V.ok x.p.st x.img x.vi ∧ t.regs.rdi.toBitVec.toNat = x.i ∧ regs x.r t
  post x t _ := ∃∗ p' : PState, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ids' : IdImg,
    ⌜entry x.p x.i x.r = .ok p' ∧ ImgOK p' img' ids' ∧ V.ok p'.st img' vi' ∧ Grow2 x.img img' ∧
      StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids' ∧
      IdKeep x.ids ids'⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
        (V.cells t.regs.r14.toBitVec vi' ∗ IdCells t.regs.r14.toBitVec ids'))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    IdAcc x.ids

/-- **`applyBC` with the id image's places kept** — the buffer appliers (PaConst,
PaNStr). -/
def applyBCT (V : Tables2) (entry : PState → Nat → R → Except Exit PState) (regs : R → MachineData → Prop)
    (B Bout : R → MachineData → SepProp) (bacc : R → MachineData → Prop) : Contract (Args V R) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
    (V.cells t.regs.r14.toBitVec x.vi ∗ (IdCells t.regs.r14.toBitVec x.ids ∗ B x.r t))
  args x t := ImgOK x.p x.img x.ids ∧ V.ok x.p.st x.img x.vi ∧ t.regs.rdi.toBitVec.toNat = x.i ∧ regs x.r t
  post x t _ := ∃∗ p' : PState, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ids' : IdImg,
    ⌜entry x.p x.i x.r = .ok p' ∧ ImgOK p' img' ids' ∧ V.ok p'.st img' vi' ∧ Grow2 x.img img' ∧
      StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids' ∧
      IdKeep x.ids ids'⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
        (V.cells t.regs.r14.toBitVec vi' ∗ (IdCells t.regs.r14.toBitVec ids' ∗ Bout x.r t)))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    IdAcc x.ids ∧ bacc x.r t

/-- **`applyBIC` with the id image's places kept** — the interning appliers
(PaNatVal, PaStrVal). `IdKeep` comes AFTER `inv p'`, so the pure block has NINE components here and eight in the
other two twins. -/
def applyBICT (V : Tables2) (entry : PState → Nat → R → Except Exit PState) (regs : R → MachineData → Prop)
    (B Bout : R → MachineData → SepProp) (bacc : R → MachineData → Prop) (inv : PState → Prop) :
    Contract (Args V R) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
    (V.cells t.regs.r14.toBitVec x.vi ∗ (IdCells t.regs.r14.toBitVec x.ids ∗ B x.r t))
  args x t := ImgOK x.p x.img x.ids ∧ V.ok x.p.st x.img x.vi ∧ t.regs.rdi.toBitVec.toNat = x.i ∧ regs x.r t ∧
    inv x.p
  post x t _ := ∃∗ p' : PState, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ids' : IdImg,
    ⌜entry x.p x.i x.r = .ok p' ∧ ImgOK p' img' ids' ∧ V.ok p'.st img' vi' ∧ Grow2 x.img img' ∧
      StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids' ∧
      inv p' ∧ IdKeep x.ids ids'⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
        (V.cells t.regs.r14.toBitVec vi' ∗ (IdCells t.regs.r14.toBitVec ids' ∗ Bout x.r t)))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    IdAcc x.ids ∧ bacc x.r t

/-! ## 2. The three exits, written once here -/

end Makers

section Parse

variable [XHost]

/-! ## 3. One line, the loop, and the whole parse -/

/-- **`psLinesC` with the id image's places kept.** This is where `IdKeep.trans'` is
used: the loop composes one line's fact with the rest, as it already composes `Grow.trans'` and `W.keep_trans`. -/
def psLinesCT (V : Tables2) (W : RestView) (room : Room) : Contract (LsArgs V W) where
  pre x t := (x.base ↦ᵣ x.L) ∗ (PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ W.ro ∗
    PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q
  args x t := t.regs.rdi.toBitVec = x.base ∧
    t.regs.rsi.toBitVec = x.base + BitVec.ofNat 64 (enc x.ls).length ∧ ConLecheX86.Prove.F1.PsView.LinesAt x.ls x.L ∧ POK V W x.p x.q
  post x t _ := ∃∗ p' : PState, ∃∗ q' : PImg V W,
    ⌜linesM room x.p x.ls = .ok p' ∧ POK V W p' q' ∧
      PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧ Grow2 x.q.img q'.img ∧ W.keep x.q.wi q'.wi ∧
      ConLecheX86.Prove.Twin.IdKeepW x.q.ids q'.ids⌝ ∗
    ((x.base ↦ᵣ x.L) ∗ (PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ W.ro ∗
      PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec q')
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK x.base x.L.length ∧ RdOK PfNat.nilAddr 16 ∧
    PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q

end Parse

section Eqs

variable [XHost]

example : True := by have := @psLinesCT.eq_1; trivial

end Eqs

end ConLecheX86.F2.Prove.Twin
