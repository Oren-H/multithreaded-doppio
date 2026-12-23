import ConLecheX86.Prove.F11.BelowKeep.IndRoute2
import ConLecheX86.Prove.F11.BelowKeep.Drv.BlockNestCtxDeclKeep
import ConLecheX86.Prove.F11.BelowKeep.Drv.PositivityDeclKeep

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.DKA
open ConLecheX86.Prove.F11.BelowKeep.TierLaw (KeepsExtTop)

namespace ConLecheX86.Compose.BelowTop.PassX

variable (T : TierI)

/-- **The block's pass extends the store and keeps every node below the old top**, given the tier law. -/
theorem dkx_checkBlockPass (hT : KeepsExtTop T) (mode : ConLeche.CheckMode) (fe : EnvV) (p₀ : BlockShape)
    (isRec : Bool) : DKX (@checkBlockPass RState T.I mode fe p₀ isRec) := by
  have h0 : DKX (@flushCaches RState) := IndRoute.dkx_flushCaches
  have h1 := IndRoute.dkx_checkBlockInds T hT mode
  have h2 := Shared.dkx_checkBlockCtors T hT mode
  have h3 := Drv.DeclKeepNC.dkx_blockNestCtx T
  have h4 := ClassWalk.dkx_checkBlockClasses T hT mode
  have h5 := Drv.DeclKeepPos.dkx_checkBlockPositivity_closed T hT mode
  have h6 := Replace.dkx_classSeeds T
  have h7 := NestWalk.dkx_nestSeeds T hT mode
  unfold checkBlockPass
  dkY

end ConLecheX86.Compose.BelowTop.PassX
