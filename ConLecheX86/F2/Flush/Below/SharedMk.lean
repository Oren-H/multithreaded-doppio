import ConLecheX86.Prove.F11.BelowKeep.Shared
import ConLecheX86.F2.Flush.Below.IndRouteMk
import ConLecheX86.F2.Models.AliasCtor

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.BelowKeep
open ConLecheX86.Prove.F11.BelowKeep.TierLaw (KeepsExtTop)
open ConLecheX86.Prove.F11.BelowKeep.DKA
open scoped ConLecheX86.Prove.F11.BelowKeep.DKA
open ConLecheX86.Prove.F11.BelowKeep.Levels
open scoped ConLecheX86.Prove.F11.BelowKeep.Levels
open ConLecheX86.Prove.F11.BelowKeep.Shared
open scoped ConLecheX86.Prove.F11.BelowKeep.Shared

namespace ConLecheX86.Prove.F11.BelowKeep.SharedMk

variable (T : TierI)

local macro_rules | `(tactic| dkY_known) => `(tactic| apply IndRouteMk.dkx_internMk)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply IndRouteMk.dkx_internLsNodeMk)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply IndRouteMk.dkx_internSMk)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply IndRouteMk.dkr_paramLevelsMk)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply IndRouteMk.dkr_pinEmptyLevelsMk)

/-- **`structCtorResidOkMk` extends the store**. -/
theorem dkx_structCtorResidOkMk (hT : KeepsExtTop T) (Ty : Handle) (lps : List Handle)
    (nP o nIdx : Nat) (cbody : Handle) :
    DKX (@Ind.structCtorResidOkMk RState T.I Ty lps nP o nIdx cbody) := by
  unfold Ind.structCtorResidOkMk; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_structCtorResidOkMk)

/-- **`checkSumCtorMk` extends the store**. -/
theorem dkx_checkSumCtorMk (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe₀ fe : EnvV) (Ty : Handle)
    (lps : List Handle) (nP nIdx : Nat) (resSort : Handle) (isProp large : Bool) (cvC : CValH)
    (nF : Nat) (cvTa : CValH) :
    DKX (@Ind.checkSumCtorMk RState T.I mode fe₀ fe Ty lps nP nIdx resSort isProp large cvC nF cvTa) := by
  unfold Ind.checkSumCtorMk; dkY

end ConLecheX86.Prove.F11.BelowKeep.SharedMk
