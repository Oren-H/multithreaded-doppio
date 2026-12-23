import ConLecheX86.F2.Compose.BelowTop.PassX
import ConLecheX86.F2.Compose.BelowTop.TailX
import ConLecheX86.F2.Prove.View.WholeLaws
import ConLecheX86.Hand.F2.Flush.Below.DeclStepBelow2R
import ConLecheX86.Hand.F2.Compose.TierF11R

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.DKA

namespace ConLecheX86.F2.Compose.BelowTop.DeclStep

/-- R copy of `T0` with the marking resolve step. -/
noncomputable abbrev T0R [XHost] (L2 : Lim2) : ConLecheX86.F2.Prove.F11.TierI :=
  ConLecheX86.F2.Compose.Tier.theTierR (ConLecheX86.F2.Prove.View.wholeLaws L2)

theorem T0_IR [XHost] (L2 : Lim2) : (T0R L2).I = Arms.indCtxR (CW L2) (KW L2) := rfl

section

variable [XHost] {L2 : Lim2}

/-- R copy of `hCB_pt` with the marking resolve step. -/
theorem hCB_ptR (C : Leaves (T0R L2))
    (h_pass : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (isRec : Bool),
      DKX (@checkBlockPassOnceF2 RState (T0R L2).I mode fe p isRec))
    (h_tl : ∀ (mode : ConLeche.CheckMode) (block : List CInfoH) (q : BlockPass) (Q : List ProjTableH),
      DKX (@checkBlockTailF2 RState (T0R L2).I mode block q Q)) :
    ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : BlockShape),
      DKX (@checkBlockDeltaF2 RState (Arms.indCtxR (CW L2) (KW L2)) mode fe block p) :=
  C.checkBlockDelta_ofF2 C.reduceMembersF2 h_pass C.blockTablesF2 h_tl

/-- R copy of `hCB_t` with the marking resolve step. -/
theorem hCB_tR (C : Leaves (T0R L2))
    (h_tl : ∀ (mode : ConLeche.CheckMode) (block : List CInfoH) (q : BlockPass) (Q : List ProjTableH),
      DKX (@checkBlockTailF2 RState (T0R L2).I mode block q Q)) :
    ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : BlockShape),
      DKX (@checkBlockDeltaF2 RState (Arms.indCtxR (CW L2) (KW L2)) mode fe block p) :=
  hCB_ptR C (fun mode fe p isRec => ConLecheX86.F2.Compose.BelowTop.PassX.dkx_checkBlockPass (T0R L2) C mode fe p isRec)
    h_tl

end

end ConLecheX86.F2.Compose.BelowTop.DeclStep
