import ConLecheX86.F2.Again.UnresolveC

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Again

/-- What the first fold may write in the nodes below the end of the reading: byte 1 of an expression's header, and the units of `FoldMay`. -/
def MayWrite (B : BitVec 64) (st : Store) (W : Nat → Prop) : Prop :=
  ∀ j, j < st.top → ∀ i, i < 4 → W (B + BitVec.ofNat 64 (4 * j + i)).toNat → ((∃ n : NodeE, st.node? j = some (.e n)) ∧ i = 1) ∨ ∃ h v, st.node? h = some v ∧ FoldMay v h j

end ConLecheX86.F2.Again
