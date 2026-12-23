import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.DefeqC
import ConLecheX86.Prove.Kept.View
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.Hand.Prove.F7.DefeqPair

open ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (LiveE)

/-- **The PAIR in the kept tables of a knot view.** -/
structure PairKView [XHost] (V : KView) where
  /-- the PAIR's image -/
  pi : V.Kept → PairImg
  /-- the rest of the kept tables' cells -/
  rest : BitVec 64 → BitVec 64 → V.Kept → SepProp
  /-- the PAIR's cells split off the kept tables' cells -/
  cells : ∀ S B k, V.keptCells S B k = (PairCells S (pi k) ∗ rest S B k)
  /-- the PAIR's geometry -/
  ok : ∀ {fe : EnvV} {x : KImg V} {σ : RState}, KRep V fe x σ → PairOK (pi x.kept)
  /-- the PAIR's words may be read -/
  acc : ∀ {S B : BitVec 64} {x : KImg V}, KAcc V S B x → RdOK (pi x.kept).base (8 * (pi x.kept).ws.length)
  /-- the PAIR's reading is the model's probe -/
  get : ∀ {fe : EnvV} {x : KImg V} {σ : RState}, KRep V fe x σ → ∀ (e : Bool) (a b : Nat), LiveE σ.store a →
    LiveE σ.store b → (pi x.kept).get e a b = ConLecheX86.F2.Prove.F7.DefeqC.pgCode (σ.getB e (a, b))

end ConLecheX86.Hand.Prove.F7.DefeqPair
