import ConLecheX86.Hand.Prove.F7.DefeqPair

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.Hand.Prove.F7.DefeqPair

open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.Kept.PairTwo (Two PutPost)
open ConLecheX86.Prove.F7 (LiveE)

/-- **The lasting write of a pair**: the geometry law and the write law of `P`. -/
structure PairPutI [XHost] (V : KView) (P : PairKView V) : Prop where
  /-- the kept tables' geometry keeps the sets' base and length -/
  geom : ∀ {k k' : V.Kept}, V.keptGeom k k' →
    (P.pi k').base = (P.pi k).base ∧ (P.pi k').ws.length = (P.pi k).ws.length
  /-- the write: the table behind it stands for the state behind the model's -/
  put : ∀ {fe : EnvV} {x : KImg V} {σ : RState} (e : Bool) (a b : Nat) (r : Bool), KRep V fe x σ →
    LiveE σ.store a → LiveE σ.store b → ∀ y : Two, PutPost (P.tab x.kept σ) ((a, b), e.toNat) r y →
    ∃ k' : V.Kept, P.pi k' = y.p ∧ P.hi k' = y.h ∧ KRep V fe { x with kept := k' } (σ.putBRaw e (a, b) r) ∧ V.keptGeom x.kept k' ∧
      ∀ S B, P.rest S B k' = P.rest S B x.kept

end ConLecheX86.Hand.Prove.F7.DefeqPair
