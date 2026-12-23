import X86WP.Mech.Contract
import ConLecheX86.Prove.F11.View
import ConLecheX86.Prove.F9.Words32RO

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.Prove.F11

/-- The walk words after a top walk of kind `k`: the area whole, (WG) at the new generation, every other kind's live
slots those of the entry (`LiveFrom`; after the bump or the wrap there are none). -/
def WalkTopAfter (k : Nat) (gen : BitVec 32) (mws : List (BitVec 64)) (gen' : BitVec 32)
    (mws' : List (BitVec 64)) : Prop :=
  mws'.length = aWords ∧ StampsLe gen' mws' ∧ ∀ j, j < 16 → j ≠ k → LiveFrom j gen mws gen' mws'

end ConLecheX86.Prove.F11
