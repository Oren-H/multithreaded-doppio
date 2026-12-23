import ConLecheX86.Prove.F11.Iota.PartsAtForms
import ConLecheX86.Prove.F11.Leaf.ParamLevels
import ConLecheX86.Prove.F11.G4.P4MajorsModel

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Iota.PA

open ConLecheX86.Prove.F11

/-! ## The variables, one at a time -/

section Gen

variable {σ : Type} [IndCtx σ]

/-- The rest of `iotaBVars rP n` after the variables `acc` are made, from position `i`. -/
def bvRest (rP n i : Nat) (acc : List Handle) : AM σ (List Handle) := do
  let rest ← iotaBVars rP n i
  pure (acc ++ rest)

end Gen

variable (T : TierI)

/-! ## Reads at the tier -/

/-! ## `iotaPartsAt`, the steps -/

/-! ## The levels and the parameters by the rule's fire -/

end ConLecheX86.Prove.F11.Iota.PA
