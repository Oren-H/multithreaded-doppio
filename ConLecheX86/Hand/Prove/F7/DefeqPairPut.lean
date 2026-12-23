import ConLecheX86.Hand.Prove.F7.DefeqPair
import ConLecheX86.F2.Prove.Kept.PutView

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.Hand.Prove.F7.DefeqPair

open ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (LiveE)

/-- **The PAIR's write in place**: the geometry law and the write law of `P`. -/
structure PairPutI [XHost] (V : KView) (P : PairKView V) : Prop where
  /-- the kept tables' geometry keeps the PAIR's base and length -/
  geom : ∀ {k k' : V.Kept}, V.keptGeom k k' →
    (P.pi k').base = (P.pi k).base ∧ (P.pi k').ws.length = (P.pi k).ws.length
  /-- the PAIR's words may be written -/
  wacc : ∀ {S B : BitVec 64} {x : KImg V}, KAcc V S B x → WrOK (P.pi x.kept).base (8 * (P.pi x.kept).ws.length)
  /-- the write with both `F_NRES` bits clear: the model's put, the new kept tables -/
  put : ∀ {fe : EnvV} {x : KImg V} {σ : RState} (e : Bool) (a b : Nat) (r : Bool), KRep V fe x σ →
    LiveE σ.store a → LiveE σ.store b →
    ConLecheX86.F2.Prove.Kept.nres x.img.us a = false → ConLecheX86.F2.Prove.Kept.nres x.img.us b = false →
    ∃ (k' : V.Kept) (σ' : RState), putBM fe e a b r σ = .ok ((), σ') ∧ σ'.store = σ.store ∧
      KRep V fe { x with kept := k' } σ' ∧ V.keptGeom x.kept k' ∧ P.pi k' = (P.pi x.kept).put e a b r ∧
      ∀ S B, P.rest S B k' = P.rest S B x.kept

end ConLecheX86.Hand.Prove.F7.DefeqPair
