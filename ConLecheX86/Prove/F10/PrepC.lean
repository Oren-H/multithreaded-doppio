import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.Prove.F1.ValBase
import ConLecheX86.M5.Prep

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.Prove.F1 (GiveUpAt)

namespace ConLecheX86.Prove.F10.Prep

/-- The image of ORDER: its base, the count word `S_ORDER_N`, its u32 cells (the capacity). -/
structure OrderImg where
  ob : BitVec 64
  m : Nat
  cells : List (BitVec 32)

/-- ORDER's cells: the two state words at `S + 1192`, `S + 1200`, then the u32 cells. -/
def OrderCells (S : BitVec 64) (o : OrderImg) : SepProp :=
  ((S + 1192#64) ↦₆₄ o.ob) ∗ ((S + 1200#64) ↦₆₄ BitVec.ofNat 64 o.m) ∗ (o.ob ↦₃₂* o.cells)

variable [XHost] in
/-- ORDER may be written over its capacity. -/
def OrderAcc (o : OrderImg) : Prop := WrOK o.ob (4 * o.cells.length)

/-- The records an order names: record `c` of `all` for each index `c` (an index out of range names none). -/
def ofOrder (all : Array DeclH) (cs : List Nat) : Array DeclH := (cs.filterMap (all[·]?)).toArray

/-- The name-flag number of the name handle `n`: the low five bits of the flag byte at
`B + 8 n + 20` (byte 4 of arena word `n + 2`). -/
def nflag (ws : List (BitVec 64)) (n : Nat) : Nat := (ws.getD (n + 2) 0#64).toNat / 2 ^ 32 % 32

/-- **The keys' flags**: every name an input record declares is in the arena, and its flag number is `k + 1`
(`k < 6`) exactly when it is the key of prelude record `k`. -/
def KeyFlags (ws : List (BitVec 64)) (keys : List Handle) (ds : Array DeclH) : Prop :=
  ∀ d ∈ ds.toList, ∀ n ∈ namesH d, n + 3 ≤ ws.length ∧ ∀ k < 6, (nflag ws n = k + 1 ↔ keys[k]? = some n)

/-- The view of the hoist area (at the state block `S`): an image type, its cells, what `pr_hoist` asks of the
store, the records and DECL (`needs`), and its access facts. -/
structure HoistSpec where
  Img : Type
  cells : BitVec 64 → Img → SepProp
  needs : Store → StoreImg → Array DeclH → DeclImg → Img → Prop
  acc : BitVec 64 → Img → Prop

/-- The ghost values of a call of `pr_hoist`: the store and its image, the records `all`, DECL's image,
ORDER's, the hoist area's. -/
structure HArgs (H : HoistSpec) where
  st : Store
  img : StoreImg
  all : Array DeclH
  d : DeclImg
  o : OrderImg
  hi : H.Img

variable [XHost]

/-- **The contract of `pr_hoist`** over the hoist view `H`: ORDER[0, M) names records of `all`; at the return
ORDER[0, M) holds `ord` with `ofOrder all ord = hoistH st (ofOrder all ORDER[0, M))`, the rest of ORDER, the
store, DECL and BLOCK as they were. -/
def hoistC (H : HoistSpec) : Contract (HArgs H) where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
    (DeclCells t.regs.r14.toBitVec x.d ∗ (OrderCells t.regs.r14.toBitVec x.o ∗ H.cells t.regs.r14.toBitVec x.hi))
  args x _ := StoreImgOK x.st x.img ∧ DeclsOK x.all x.d ∧ H.needs x.st x.img x.all x.d x.hi ∧
    x.o.m ≤ x.o.cells.length ∧ ∀ j < x.o.m, (x.o.cells.getD j 0#32).toNat < x.all.size
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ DeclAcc t.regs.r14.toBitVec x.d ∧
    OrderAcc x.o ∧ H.acc t.regs.r14.toBitVec x.hi
  post x t _ := ∃∗ ord : List Nat, ∃∗ hi' : H.Img,
    ⌜ord.length = x.o.m ∧ (∀ c ∈ ord, c < x.all.size) ∧
      ofOrder x.all ord = hoistH x.st (ofOrder x.all ((x.o.cells.take x.o.m).map (·.toNat))) ∧
      H.acc t.regs.r14.toBitVec hi'⌝ ∗
    (StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      (DeclCells t.regs.r14.toBitVec x.d ∗
        (OrderCells t.regs.r14.toBitVec ⟨x.o.ob, x.o.m, ord.map (BitVec.ofNat 32) ++ x.o.cells.drop x.o.m⟩ ∗
          H.cells t.regs.r14.toBitVec hi')))
  ends _ t a s := GiveUpAt t a s

/-- The ghost values of a call of `pr_prepare`: the store and its image, the prelude records `pre` and the
input records `ds` (DECL = `pre ++ ds`), the prelude keys, DECL's image, ORDER's, the hoist area's. -/
structure Args (H : HoistSpec) where
  st : Store
  img : StoreImg
  pre : Array DeclH
  ds : Array DeclH
  keys : List Handle
  d : DeclImg
  o : OrderImg
  hi : H.Img

/-- **The contract of `pr_prepare`** over the hoist view `H`: M5's `prepH st pre ds` returns the records of
the order `ord` that ORDER holds at the return (`S_ORDER_N = |ord|`); the store, DECL and BLOCK as they were. -/
def prPrepC (H : HoistSpec) : Contract (Args H) where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
    (DeclCells t.regs.r14.toBitVec x.d ∗ (OrderCells t.regs.r14.toBitVec x.o ∗ H.cells t.regs.r14.toBitVec x.hi))
  args x _ := StoreImgOK x.st x.img ∧ DeclsOK (x.pre ++ x.ds) x.d ∧ x.pre.size = 6 ∧
    keysH x.pre.toList = .ok x.keys ∧ KeyFlags x.img.ws x.keys x.ds ∧ 2 ^ 28 ≤ x.o.cells.length ∧
    H.needs x.st x.img (x.pre ++ x.ds) x.d x.hi
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ DeclAcc t.regs.r14.toBitVec x.d ∧
    OrderAcc x.o ∧ H.acc t.regs.r14.toBitVec x.hi
  post x t _ := ∃∗ ord : List Nat, ∃∗ hi' : H.Img,
    ⌜prepH x.st x.pre x.ds = .ok (ofOrder (x.pre ++ x.ds) ord) ∧ (∀ c ∈ ord, c < (x.pre ++ x.ds).size) ∧
      H.acc t.regs.r14.toBitVec hi'⌝ ∗
    (StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      (DeclCells t.regs.r14.toBitVec x.d ∗
        (OrderCells t.regs.r14.toBitVec ⟨x.o.ob, ord.length, ord.map (BitVec.ofNat 32) ++ x.o.cells.drop ord.length⟩ ∗
          H.cells t.regs.r14.toBitVec hi')))
  ends _ t a s := GiveUpAt t a s

end ConLecheX86.Prove.F10.Prep
