import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.Prove.F7.KFacts
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Leaf

namespace ConLecheX86.Prove.F11.Leaf.ParamLevels

/-! ## The model's side -/

section Model

variable {σ : Type} [IndCtx σ]

/-- The rest of the model's walk after the handles `us` are made: the walk of the names `lps` left. -/
def restRun (lps us : List Handle) : AM σ (List Handle) := do
  let rest ← paramLevels.go lps
  pure (us ++ rest)

end Model

/-! ## Memory -/

/-! ## The cuts -/

variable [XHost] (T : TierI)

section Regions

variable (nd : Nat)

end Regions

end ConLecheX86.Prove.F11.Leaf.ParamLevels
