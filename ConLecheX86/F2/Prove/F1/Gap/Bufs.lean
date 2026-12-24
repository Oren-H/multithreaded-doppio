import ConLecheX86.F2.Prove.F1.Gap.Law
import ConLecheX86.Prove.F1.PaNatVal

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche.Frontend
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.Apply (IdAcc)
open ConLecheX86.Prove.Twin (IdKeep)
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F1.Gap

def RenE {R : Type} (mk : Nat → R → LineRec) (entry : PState → Nat → R → Except Exit PState) (p : PState) (m : RenMap) (i : Nat) (r : R) (p' : PState) (m' : RenMap) : Prop :=
  ∃ j r', renLine m (mk i r) = some (mk j r', m') ∧ entry p j r' = .ok p'

variable [XHost]

/-- **An applier with a buffer.** -/
def applyBG (V : Tables2) {R : Type} (mk : Nat → R → LineRec) (entry : PState → Nat → R → Except Exit PState) (regs : R → MachineData → Prop)
    (B Bout : R → MachineData → SepProp) (bacc : R → MachineData → Prop) : Contract (GArgs V R) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ (V.cells t.regs.r14.toBitVec x.vi ∗ (GCells t.regs.r14.toBitVec x.ids x.g ∗ B x.r t))
  args x t := GapOK x.p x.m x.img x.ids x.g ∧ V.ok x.p.st x.img x.vi ∧ t.regs.rdi.toBitVec.toNat = x.i ∧ regs x.r t
  post x t _ := ∃∗ p' : PState, ∃∗ m' : RenMap, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ids' : ConLecheX86.Prove.F1.Apply.IdImg, ∃∗ g' : Bool,
    ⌜RenE mk entry x.p x.m x.i x.r p' m' ∧ GapOK p' m' img' ids' g' ∧ V.ok p'.st img' vi' ∧ Grow2 x.img img' ∧
      StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids' ∧ IdKeep x.ids ids' ∧
        MarkOK x.ids x.g g' (mk x.i x.r)⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ (V.cells t.regs.r14.toBitVec vi' ∗ (GCells t.regs.r14.toBitVec ids' g' ∗ Bout x.r t)))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ IdAcc x.ids ∧ ConLecheX86.Prove.F1.Apply.NamAcc t.regs.r14.toBitVec ∧ bacc x.r t

/-- **An applier with a buffer that keeps a fact of the parse state.** -/
def applyBIG (V : Tables2) {R : Type} (mk : Nat → R → LineRec) (entry : PState → Nat → R → Except Exit PState) (regs : R → MachineData → Prop)
    (B Bout : R → MachineData → SepProp) (bacc : R → MachineData → Prop) (inv : PState → Prop) : Contract (GArgs V R) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ (V.cells t.regs.r14.toBitVec x.vi ∗ (GCells t.regs.r14.toBitVec x.ids x.g ∗ B x.r t))
  args x t := GapOK x.p x.m x.img x.ids x.g ∧ V.ok x.p.st x.img x.vi ∧ t.regs.rdi.toBitVec.toNat = x.i ∧ regs x.r t ∧ inv x.p
  post x t _ := ∃∗ p' : PState, ∃∗ m' : RenMap, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ids' : ConLecheX86.Prove.F1.Apply.IdImg, ∃∗ g' : Bool,
    ⌜RenE mk entry x.p x.m x.i x.r p' m' ∧ GapOK p' m' img' ids' g' ∧ V.ok p'.st img' vi' ∧ Grow2 x.img img' ∧
      StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids' ∧ inv p' ∧ IdKeep x.ids ids' ∧
        MarkOK x.ids x.g g' (mk x.i x.r)⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ (V.cells t.regs.r14.toBitVec vi' ∗ (GCells t.regs.r14.toBitVec ids' g' ∗ Bout x.r t)))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ IdAcc x.ids ∧ ConLecheX86.Prove.F1.Apply.NamAcc t.regs.r14.toBitVec ∧ bacc x.r t

/-- `pa_natval`'s record: the literal whose digit text is `ds`. -/
def natRec (i : Nat) (ds : List UInt8) : LineRec := .expr i (.natVal (ConLecheX86.Prove.F1.PaNatVal.dv ds))

end ConLecheX86.F2.Prove.F1.Gap
