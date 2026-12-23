import ConLecheX86.Prove.F1.ApplyB
import ConLecheX86.Prove.Store.GenMakers

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F1.Apply

variable [XHost]
variable {V : Tables} {R : Type}

/-- **The contract of a buffer applier with an invariant `inv` of the parse state.** -/
def applyBIC (V : Tables) (entry : PState → Nat → R → Except Exit PState) (regs : R → MachineData → Prop)
    (B Bout : R → MachineData → SepProp) (bacc : R → MachineData → Prop) (inv : PState → Prop) :
    Contract (Args V R) where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
    (V.cells t.regs.r14.toBitVec x.vi ∗ (IdCells t.regs.r14.toBitVec x.ids ∗ B x.r t))
  args x t := ImgOK x.p x.img x.ids ∧ V.ok x.p.st x.img x.vi ∧ t.regs.rdi.toBitVec.toNat = x.i ∧ regs x.r t ∧
    inv x.p
  post x t _ := ∃∗ p' : PState, ∃∗ img' : StoreImg, ∃∗ vi' : V.Img, ∃∗ ids' : IdImg,
    ⌜entry x.p x.i x.r = .ok p' ∧ ImgOK p' img' ids' ∧ V.ok p'.st img' vi' ∧ Grow x.img img' ∧
      StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids' ∧
      inv p'⌝ ∗
      (StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
        (V.cells t.regs.r14.toBitVec vi' ∗ (IdCells t.regs.r14.toBitVec ids' ∗ Bout x.r t)))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    IdAcc x.ids ∧ bacc x.r t

/-- The equation lemma of `applyBIC`, made once here (see `applyC`'s). -/
example : True := by have := @applyBIC.eq_1; trivial

theorem outBI_end {entry : PState → Nat → R → Except Exit PState} {regs : R → MachineData → Prop}
    {B Bout : R → MachineData → SepProp} {bacc : R → MachineData → Prop} {inv : PState → Prop} {d : Nat}
    {x : Args V R} {F : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (ha : GiveUp a) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) :
    (applyBIC V entry regs B Bout bacc inv).Outcome d x F ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

end ConLecheX86.Prove.F1.Apply
