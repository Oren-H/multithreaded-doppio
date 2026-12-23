import ConLecheX86.Prove.F10.PrepC

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.Prove.F10.Prep

namespace ConLecheX86.Prove.F10.HoistC16

/-- The fifteen `Nat` operations in the flag order (op number `g` = flag `8 + g`). -/
def opNames : List Name := natOpNames ++ natDivModNames

/-- The name of op `g`. -/
def opName (g : Nat) : Name := opNames.getD g .anonymous

def depsRows : List (List Nat) :=
  [[0], [1], [0, 2], [1, 3], [1, 3, 4], [5], [6], [0, 2, 6, 7], [0, 2, 6, 8], [6, 8, 9],
   [1, 3, 6, 7, 8, 10], [1, 2, 3, 6, 7, 8, 11], [1, 3, 6, 7, 8, 12], [2, 3, 6, 13], [2, 6, 7, 14]]

/-- One row's 8 bytes. -/
def rowBytes (r : List Nat) : List (BitVec 8) :=
  ((r.length :: r) ++ List.replicate (7 - r.length) 0).map (BitVec.ofNat 8)

/-- The table's 120 bytes. -/
def depsBytes : List (BitVec 8) := depsRows.flatMap rowBytes

/-- The image of the hoist area: the base word `S_HOISTIX_BASE`, the size word `S_HOISTIX_BYTES` (at most the
full map's `C_HOISTIX` = 2^34, the size the text's arithmetic is proved for) and the area's bytes. -/
structure HImg where
  hb : BitVec 64
  hx : Nat
  hx34 : hx ≤ 2 ^ 34
  area : List (BitVec 8)

/-- A name's op flag: the flag byte is in the arena, and its number is `8 + g` (`g < 15`) exactly when the
name is the store's handle of op `g`. -/
def OpFlag (ws : List (BitVec 64)) (st : Store) (n : Handle) : Prop :=
  n + 3 ≤ ws.length ∧ ∀ g < 15, (nflag ws n = 8 + g ↔ findN? st (opName g) = some n)

/-- **What `pr_hoist` asks at the call** beside `hoistC`'s own arguments. -/
structure HNeeds (st : Store) (img : StoreImg) (all : Array DeclH) (d : DeclImg) (hi : HImg) : Prop where
  zero : hi.area = List.replicate hi.hx 0
  cap28 : d.cap ≤ 2 ^ 28
  bcap30 : d.bcap ≤ 2 ^ 30
  dec : ∀ d ∈ all.toList, (st.decD d).isSome
  flags : ∀ d ∈ all.toList, ∀ n ∈ namesH d, OpFlag img.ws st n

variable [XHost]

/-- The table's address. -/
abbrev depsA : BitVec 64 := (Kraken.Labels.label! "pr_hoist__deps").toBitVec

/-- The cells of the hoist view at the state block `S`. -/
def HCells (S : BitVec 64) (hi : HImg) : SepProp :=
  ((S + 1608#64) ↦₆₄ hi.hb) ∗ (((S + 2160#64) ↦₆₄ BitVec.ofNat 64 hi.hx) ∗
    ((hi.hb ↦ₛ hi.area) ∗ (depsA ↦ᵣ depsBytes)))

/-- The access facts of the hoist view. -/
def HAcc (_S : BitVec 64) (hi : HImg) : Prop := WrOK hi.hb hi.area.length ∧ RdOK depsA 120

/-- **The hoist view** `pr_hoist`'s contract is proved over. -/
def hoistV : HoistSpec where
  Img := HImg
  cells := HCells
  needs st img all d hi := HNeeds st img all d hi
  acc := HAcc

end ConLecheX86.Prove.F10.HoistC16
