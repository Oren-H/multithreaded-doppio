import ConLecheX86.F2.Prove.Kept.FreshUse
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.View
import X86WP.Loop.Tactic
import ConLecheX86.Prove.Kept.PmGet
import X86WP.Heap.FldSimp
import ConLecheX86.Prove.Kept.Tail

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs freshC fCells FreshWords NameOK)
open ConLecheX86.F2.Prove.Kept.TypePut (FreshOK)
open ConLecheX86.F2.Prove.Kept.FreshUse (FStep FreshNext)
open ConLecheX86.Prove.Kept (PairImg PairCells TowerCell PairOK)
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.F2.Prove.Kept.PmPut

/-- The ghost values of a call: `kr_fresh`'s (at key `a`), the PAIR image, the tower, the keys, the verdict. -/
structure Args where
  fx : FArgs
  p : PairImg
  e : Bool
  a : Nat
  b : Nat
  r : Bool
  /-- the generation of the overlay, `S_OVL_GEN` -/
  gen : Nat

/-- The store and image after: none, one or two calls of `kr_fresh`, as the code makes them. -/
def Post (x : Args) (st' : Store) (img' : StoreImg2) : Prop :=
  if nres x.fx.img.us x.a then
    ∃ st1 img1, FStep x.fx.st x.fx.V x.fx.img x.a st1 img1 ∧
      (if nres img1.us x.a then st' = st1 ∧ img' = img1
       else if nres img1.us x.b then FStep st1 x.fx.V img1 x.b st' img'
       else st' = st1 ∧ img' = img1)
  else if nres x.fx.img.us x.b then FStep x.fx.st x.fx.V x.fx.img x.b st' img'
  else st' = x.fx.st ∧ img' = x.fx.img

variable [XHost]

end ConLecheX86.F2.Prove.Kept.PmPut
