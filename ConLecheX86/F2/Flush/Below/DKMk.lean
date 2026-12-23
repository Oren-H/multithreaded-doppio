import ConLecheX86.Prove.F11.BelowKeep.DK
import ConLecheX86.F2.Flush.Below.IndRouteMk
import ConLecheX86.F2.Models.AliasRec

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.DKA

namespace ConLecheX86.Prove.F11.BelowKeep.DKMk

variable (T : TierI)

local macro_rules | `(tactic| dkY_known) => `(tactic| apply IndRouteMk.dkx_internSMk)

/-- `DKA.dkx_blockRecNameSetOk` at `Ind.blockRecNameSetOkMk`. -/
theorem dkx_blockRecNameSetOkMk (ms : List MemberShape) (recs : List RecShape) :
    DKX (@Ind.blockRecNameSetOkMk RState T.I ms recs) := by
  unfold Ind.blockRecNameSetOkMk; dkY
local macro_rules | `(tactic| dkY_known) => `(tactic| apply dkx_blockRecNameSetOkMk)

/-- `DKA.dkx_targetRecPins` at `Ind.targetRecPinsMk`. -/
theorem dkx_targetRecPinsMk (p : BlockShape) (block : List CInfoH) :
    DKX (@Ind.targetRecPinsMk RState T.I p block) := by
  unfold Ind.targetRecPinsMk; dkY

end ConLecheX86.Prove.F11.BelowKeep.DKMk
