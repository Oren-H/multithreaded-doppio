import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F10.HoistSpec

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.F2.Prove.F10.Prep

namespace ConLecheX86.F2.Prove.F10.Hoist
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.Hoist

def OpFlag (us : List (BitVec 32)) (st : Store) (n : Handle) : Prop :=
  n + 6 ≤ us.length ∧ ∀ g < 15, (nflag us n = 8 + g ↔ findN? st (opName g) = some n)

/-- **What `pr_hoist` asks at the call** beside `hoistC`'s own arguments. -/
structure HNeeds (st : Store) (img : StoreImg2) (all : Array DeclH) (hi : HImg) : Prop where
  zero : hi.area = List.replicate (2 ^ 34) 0
  dec : ∀ d ∈ all.toList, (st.decD d).isSome
  flags : ∀ d ∈ all.toList, ∀ n ∈ namesH d, OpFlag img.us st n

variable [XHost]

def hoistV : ConLecheX86.F2.Prove.F10.Prep.HoistSpec where
  Img := HImg
  cells := HCells
  needs st img all _ hi := HNeeds st img all hi
  acc := HAcc

end ConLecheX86.F2.Prove.F10.Hoist
