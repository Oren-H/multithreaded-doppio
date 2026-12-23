import ConLecheX86.Prove.Store.GenLemmas
import ConLecheX86.F2.Store.Views2

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.Store

/-- The low half of a header unit read as a word is the unit. -/
theorem setWidth_hdrAt (us : List (BitVec 32)) (j : Nat) :
    (BitVec.setWidth 32 (hdrAt us j)).toNat = (us.getD j 0).toNat := by
  unfold hdrAt
  simp only [BitVec.toNat_setWidth]
  have := (us.getD j 0).isLt
  omega

end ConLecheX86.Prove.Store
