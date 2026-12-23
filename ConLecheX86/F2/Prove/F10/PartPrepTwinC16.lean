import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.Prove.F10.PartPrepTwinC16

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.Prove.F1 (GiveUpAt)
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.F2.Prove.F10.Prep

namespace ConLecheX86.F2.Prove.F10.PrepTwinC16

variable [XHost]

def hoistCK (H : HoistSpec) (K : H.Img → H.Img → Prop) : Contract (HArgs H) :=
  { hoistC H with
    post := fun x t _ => ∃∗ ord : List Nat, ∃∗ hi' : H.Img,
      ⌜ord.length = x.o.m ∧ (∀ c ∈ ord, c < x.all.size) ∧
        ofOrder x.all ord = hoistH x.st (ofOrder x.all ((x.o.cells.take x.o.m).map (·.toNat))) ∧
        H.acc t.regs.r14.toBitVec hi' ∧ K x.hi hi'⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
        (DeclCells t.regs.r14.toBitVec x.d ∗
          (OrderCells t.regs.r14.toBitVec ⟨x.o.ob, x.o.m, ord.map (BitVec.ofNat 32) ++ x.o.cells.drop x.o.m⟩ ∗
            H.cells t.regs.r14.toBitVec hi'))) }

def prPrepCK (H : HoistSpec) (K : H.Img → H.Img → Prop) : Contract (Args H) :=
  { ConLecheX86.F2.Prove.F10.PrepC16.prPrepC H with
    post := fun x t _ => ∃∗ ord : List Nat, ∃∗ hi' : H.Img,
      ⌜prepH x.st x.pre x.ds = .ok (ofOrder (x.pre ++ x.ds) ord) ∧ (∀ c ∈ ord, c < (x.pre ++ x.ds).size) ∧
        H.acc t.regs.r14.toBitVec hi' ∧ K x.hi hi'⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
        (DeclCells t.regs.r14.toBitVec x.d ∗
          (OrderCells t.regs.r14.toBitVec
              ⟨x.o.ob, ord.length, ord.map (BitVec.ofNat 32) ++ x.o.cells.drop ord.length⟩ ∗
            H.cells t.regs.r14.toBitVec hi'))) }

/-- **The keep at the concrete view** `HoistC16.hoistV`: the returned area has the base word, the byte length and the size word it was
given. -/
def hiKeep16 : ConLecheX86.Prove.F10.HoistC16.HImg → ConLecheX86.Prove.F10.HoistC16.HImg → Prop :=
  fun hi hi' => hi'.hb = hi.hb ∧ hi'.area.length = hi.area.length ∧ hi'.hx = hi.hx

/-- The hoist's twin at the concrete view, the premise that carries it. -/
abbrev hoistTC : Contract (HArgs ConLecheX86.F2.Prove.F10.HoistC16.hoistV) :=
  hoistCK ConLecheX86.F2.Prove.F10.HoistC16.hoistV hiKeep16

end ConLecheX86.F2.Prove.F10.PrepTwinC16
