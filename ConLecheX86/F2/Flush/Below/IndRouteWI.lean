import ConLecheX86.F2.Copies.BelowKeepH2

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.DKA

namespace ConLecheX86.F2.Flush.Below.IndRouteWI

theorem hWI_closed : ∀ [XHost] (T : ConLecheX86.F2.Prove.F11.TierI),
      (∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : Ind.BlockShape),
        DKX (@Ind.checkBlockDeltaF2 RState T.I mode fe block p)) →
      ∀ (fe : EnvV) (block : List CInfoH) (nP : Nat), DKX (@Ind.checkIndDeltaF2 RState T.I fe block nP) := by
  intro _ T
  exact ConLecheX86.Prove.F11.BelowKeep.IndRoute.dkx_checkIndDeltaF2 T

end ConLecheX86.F2.Flush.Below.IndRouteWI
