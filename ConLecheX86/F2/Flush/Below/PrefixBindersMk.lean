import ConLecheX86.F2.Flush.Below.IndRouteMk

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.DKA

namespace ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeepPBMk

variable (T : TierI)

local macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.IndRouteMk.dkx_internMk)
local macro_rules | `(tactic| dkY_known) => `(tactic| apply ConLecheX86.Prove.F11.BelowKeep.IndRouteMk.dkx_internLsNodeMk)

theorem dkx_targetMajorDefaultMk : DKX (@Ind.targetMajorDefaultMk RState T.I) := by
  unfold Ind.targetMajorDefaultMk Ind.pinEmptyLevelsMk; dkY

end ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeepPBMk
