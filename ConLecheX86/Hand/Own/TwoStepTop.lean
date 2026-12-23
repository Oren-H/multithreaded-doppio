import ConLecheX86.Check.TwoStepLemmas
import ConLecheX86.Hand.Own.StrongCarve

open Kraken.X64

namespace ConLecheX86.Hand.Own.TwoStepTop

open ConLecheX86.Check ConLecheX86.Hand.Own.Weak ConLecheX86.Hand.Own.PinCells
open ConLecheX86.Hand.Own.PinCarve (blockDirs)
open ConLecheX86.Hand.Own.StrongCarve (PinTie twoStep_of_carve)

/-- **The statement of the two calls at con-leche's own prelude and pin list, for every text**, from the four facts. -/
theorem twoStep_top_of {code ro pre post : Program} {ws : List Int64} {buf : List UInt8}
    (hdata : ∀ d ∈ ro, isInstrDir d = false)
    (hsplit : ro = pre ++ blockDirs ws ++ post)
    (htie : PinTie ws buf)
    (hT : TwoStepOwnW CallInE code ro) :
    Strong.TwoStepStatementOf code ro :=
  twoStep_of_carve htie hdata hsplit hT

end ConLecheX86.Hand.Own.TwoStepTop
