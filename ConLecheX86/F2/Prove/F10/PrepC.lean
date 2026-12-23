import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.Prove.F1.ValBase
import ConLecheX86.M5.Prep
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F10.PrepC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.Prove.F1 (GiveUpAt)

namespace ConLecheX86.F2.Prove.F10.Prep
open_if_ns ConLecheX86.Prove.F10.Prep
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10

variable [XHost] in
def nflag (us : List (BitVec 32)) (n : Nat) : Nat := (us.getD (n + 5) 0#32).toNat % 32

/-- `nflag` is what the readers compute: byte 0 of unit `n + 5` zero-extended (`movzbl 20(%r15,%rdx,4)`), then
`and $31`. -/
theorem nflag_eq_text (us : List (BitVec 32)) (n : Nat) :
    nflag us n = ((((us.getD (n + 5) 0#32).setWidth 8).setWidth 32) &&& 31#32).toNat := by
  unfold nflag
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [show (31 % 2 ^ 32 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

def KeyFlags (us : List (BitVec 32)) (keys : List Handle) (ds : Array DeclH) : Prop :=
  ∀ d ∈ ds.toList, ∀ n ∈ namesH d, n + 6 ≤ us.length ∧ ∀ k < 5, (nflag us n = k + 1 ↔ keys[k]? = some n)

/-- The view of the hoist area (at the state block `S`): an image type, its cells, what `pr_hoist` asks of the
store, the records and DECL (`needs`), and its access facts. -/
structure HoistSpec where
  Img : Type
  cells : BitVec 64 → Img → SepProp
  needs : Store → StoreImg2 → Array DeclH → DeclImg → Img → Prop
  acc : BitVec 64 → Img → Prop

/-- The ghost values of a call of `pr_hoist`: the store and its image, the records `all`, DECL's image,
ORDER's, the hoist area's. -/
structure HArgs (H : HoistSpec) where
  st : Store
  img : StoreImg2
  all : Array DeclH
  d : DeclImg
  o : ConLecheX86.Prove.F10.Prep.OrderImg
  hi : H.Img

variable [XHost]

/-- **The contract of `pr_hoist`** over the hoist view `H`: ORDER[0, M) names records of `all`; at the return
ORDER[0, M) holds `ord` with `ofOrder all ord = hoistH st (ofOrder all ORDER[0, M))`, the rest of ORDER, the
store, DECL and BLOCK as they were. -/
def hoistC (H : HoistSpec) : Contract (HArgs H) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
    (DeclCells t.regs.r14.toBitVec x.d ∗ (ConLecheX86.Prove.F10.Prep.OrderCells t.regs.r14.toBitVec x.o ∗ H.cells t.regs.r14.toBitVec x.hi))
  args x _ := StoreImgOK2 x.st x.img ∧ DeclsOK x.all x.d ∧ H.needs x.st x.img x.all x.d x.hi ∧
    x.o.m ≤ x.o.cells.length ∧ ∀ j < x.o.m, (x.o.cells.getD j 0#32).toNat < x.all.size
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ DeclAcc t.regs.r14.toBitVec x.d ∧
    ConLecheX86.Prove.F10.Prep.OrderAcc x.o ∧ H.acc t.regs.r14.toBitVec x.hi
  post x t _ := ∃∗ ord : List Nat, ∃∗ hi' : H.Img,
    ⌜ord.length = x.o.m ∧ (∀ c ∈ ord, c < x.all.size) ∧
      ConLecheX86.Prove.F10.Prep.ofOrder x.all ord = hoistH x.st (ConLecheX86.Prove.F10.Prep.ofOrder x.all ((x.o.cells.take x.o.m).map (·.toNat))) ∧
      H.acc t.regs.r14.toBitVec hi'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      (DeclCells t.regs.r14.toBitVec x.d ∗
        (ConLecheX86.Prove.F10.Prep.OrderCells t.regs.r14.toBitVec ⟨x.o.ob, x.o.m, ord.map (BitVec.ofNat 32) ++ x.o.cells.drop x.o.m⟩ ∗
          H.cells t.regs.r14.toBitVec hi')))
  ends _ t a s := GiveUpAt t a s

/-- The ghost values of a call of `pr_prepare`: the store and its image, the prelude records `pre` and the
input records `ds` (DECL = `pre ++ ds`), the prelude keys, DECL's image, ORDER's, the hoist area's. -/
structure Args (H : HoistSpec) where
  st : Store
  img : StoreImg2
  pre : Array DeclH
  ds : Array DeclH
  keys : List Handle
  d : DeclImg
  o : ConLecheX86.Prove.F10.Prep.OrderImg
  hi : H.Img

/-- **The contract of `pr_prepare`** over the hoist view `H`: M5's `prepH st pre ds` returns the records of
the order `ord` that ORDER holds at the return (`S_ORDER_N = |ord|`); the store, DECL and BLOCK as they were. -/
def prPrepC (H : HoistSpec) : Contract (Args H) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
    (DeclCells t.regs.r14.toBitVec x.d ∗ (ConLecheX86.Prove.F10.Prep.OrderCells t.regs.r14.toBitVec x.o ∗ H.cells t.regs.r14.toBitVec x.hi))
  args x _ := StoreImgOK2 x.st x.img ∧ DeclsOK (x.pre ++ x.ds) x.d ∧ x.pre.size = 5 ∧
    keysH x.pre.toList = .ok x.keys ∧ KeyFlags x.img.us x.keys x.ds ∧ 2 ^ 28 ≤ x.o.cells.length ∧
    H.needs x.st x.img (x.pre ++ x.ds) x.d x.hi
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ DeclAcc t.regs.r14.toBitVec x.d ∧
    ConLecheX86.Prove.F10.Prep.OrderAcc x.o ∧ H.acc t.regs.r14.toBitVec x.hi
  post x t _ := ∃∗ ord : List Nat, ∃∗ hi' : H.Img,
    ⌜prepH x.st x.pre x.ds = .ok (ConLecheX86.Prove.F10.Prep.ofOrder (x.pre ++ x.ds) ord) ∧ (∀ c ∈ ord, c < (x.pre ++ x.ds).size) ∧
      H.acc t.regs.r14.toBitVec hi'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      (DeclCells t.regs.r14.toBitVec x.d ∗
        (ConLecheX86.Prove.F10.Prep.OrderCells t.regs.r14.toBitVec ⟨x.o.ob, ord.length, ord.map (BitVec.ofNat 32) ++ x.o.cells.drop ord.length⟩ ∗
          H.cells t.regs.r14.toBitVec hi')))
  ends _ t a s := GiveUpAt t a s

end ConLecheX86.F2.Prove.F10.Prep
