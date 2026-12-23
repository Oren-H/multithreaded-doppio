import ConLecheX86.Compose.BelowTop.ArmsJoin
import ConLecheX86.Prove.F11.BelowKeep.BlockDelta
import ConLecheX86.Prove.F11.BelowKeep.Drv.ReduceMembersDeclKeep
import ConLecheX86.Prove.F11.BelowKeep.Drv.BlockTablesDeclKeep
import ConLecheX86.Compose.BelowTop.PassX

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.DKA

namespace ConLecheX86.Compose.BelowTop.DeclStep

section
variable [XHost]

/-- The tier law at the composition's tier. -/
theorem hT0 : ConLecheX86.Prove.F11.BelowKeep.TierLaw.KeepsExtTop T0 :=
  ConLecheX86.Compose.BelowTop.TheTier.keepsExtTop_theTier ConLecheX86.Prove.View.wholeLaws

/-- **The block check extends the store at `T0`**, given the pass and the tail. -/
theorem hCB_pt
    (h_pass : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (isRec : Bool),
      DKX (@checkBlockPass RState (T0).I mode fe p isRec))
    (h_tl : ∀ (mode : ConLeche.CheckMode) (block : List CInfoH) (q : BlockPass) (Q : List ProjTableH),
      DKX (@checkBlockTail RState (T0).I mode block q Q)) :
    ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : BlockShape),
      DKX (@checkBlockDelta RState (T0).I mode fe block p) :=
  ConLecheX86.Prove.F11.BelowKeep.IndRoute.dkx_checkBlockDelta_of T0
    (fun mode fe nP ms => ConLecheX86.Prove.F11.BelowKeep.Drv.DeclKeepRM.dkx_reduceMembers T0 hT0 mode fe nP ms)
    h_pass
    (fun p ms => ConLecheX86.Prove.F11.BelowKeep.Drv.BlockTablesKeep.dkx_blockTables T0 p ms)
    h_tl

/-- **The block check extends the store at `T0`, given only the tail** (the pass is `PassX.dkx_checkBlockPass`). -/
theorem hCB_t
    (h_tl : ∀ (mode : ConLeche.CheckMode) (block : List CInfoH) (q : BlockPass) (Q : List ProjTableH),
      DKX (@checkBlockTail RState (T0).I mode block q Q)) :
    ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : BlockShape),
      DKX (@checkBlockDelta RState (T0).I mode fe block p) :=
  hCB_pt (fun mode fe p isRec => ConLecheX86.Compose.BelowTop.PassX.dkx_checkBlockPass T0 hT0 mode fe p isRec) h_tl

end

end ConLecheX86.Compose.BelowTop.DeclStep
