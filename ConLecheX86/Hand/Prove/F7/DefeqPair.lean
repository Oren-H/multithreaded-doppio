import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.DefeqC
import ConLecheX86.F2.Prove.Kept.PairTwoC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.Hand.Prove.F7.DefeqPair

open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.Kept.PairTwo (Two)
open ConLecheX86.F2.Prove.Kept.PairHome (HImg HCells Key)
open ConLecheX86.F2.Prove.Kept.PairFar (FarAcc)
open ConLecheX86.Prove.Kept (PairImg PairCells)
open ConLecheX86.Prove.F7 (LiveE)

/-- **The pairs' table in the kept tables of a knot view**, its cells and its access. -/
structure PairImgs [XHost] (V : KView) where
  /-- the sets' image -/
  pi : V.Kept → PairImg
  /-- the second home's image -/
  hi : V.Kept → HImg
  /-- the map that the second home holds at a state -/
  sec : RState → Std.HashMap Key Bool
  /-- the rest of the kept tables' cells -/
  rest : BitVec 64 → BitVec 64 → V.Kept → SepProp
  /-- the table's cells split off the kept tables' cells -/
  cells : ∀ S B k, V.keptCells S B k = ((PairCells S (pi k) ∗ HCells S (hi k)) ∗ rest S B k)
  /-- its words may be read and written -/
  acc : ∀ {S B : BitVec 64} {x : KImg V}, KAcc V S B x → FarAcc (hi x.kept) S ∧ WrOK (pi x.kept).base (8 * (pi x.kept).ws.length)

/-- The table whole. -/
def PairImgs.tab [XHost] {V : KView} (P : PairImgs V) (k : V.Kept) (σ : RState) : Two := ⟨P.pi k, P.hi k, P.sec σ⟩

/-- **The pairs' table in a knot view**: it stands, and its look is the model's. -/
structure PairKView [XHost] (V : KView) extends PairImgs V where
  /-- the table stands -/
  ok : ∀ {fe : EnvV} {x : KImg V} {σ : RState}, KRep V fe x σ → (toPairImgs.tab x.kept σ).OK
  /-- the machine's look is the model's -/
  get : ∀ {fe : EnvV} {x : KImg V} {σ : RState}, KRep V fe x σ → ∀ (e : Bool) (a b : Nat), LiveE σ.store a →
    LiveE σ.store b → (toPairImgs.tab x.kept σ).get e a b = ConLecheX86.F2.Prove.F7.DefeqC.pgCode (ConLecheX86.F2.Prove.F7.DefeqC.last σ e a b)

end ConLecheX86.Hand.Prove.F7.DefeqPair
