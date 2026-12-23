import ConLecheX86.Hand.F2.Flush.Below.DeclStepBelow2R

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.DKA

namespace ConLecheX86.F2.Compose.BelowTop.DeclStep

theorem hIR_of_tierR {L2 : Lim2} {mkB : EnvV → Bodies} (T : ConLecheX86.F2.Prove.F11.TierI)
    (hT : T.I = Arms.indCtxR (CWB L2 mkB) (KWB L2 mkB))
    (hW : ∀ (T : ConLecheX86.F2.Prove.F11.TierI),
      (∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : Ind.BlockShape),
        DKX (@Ind.checkBlockDeltaF2 RState T.I mode fe block p)) →
      ∀ (fe : EnvV) (block : List CInfoH) (nP : Nat), DKX (@Ind.checkIndDeltaF2 RState T.I fe block nP)) :
    (∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : Ind.BlockShape),
        DKX (@Ind.checkBlockDeltaF2 RState (Arms.indCtxR (CWB L2 mkB) (KWB L2 mkB)) mode fe block p)) →
      ∀ (fe : EnvV) (block : List CInfoH) (nP : Nat),
        DKX (@Ind.checkIndDeltaF2 RState (Arms.indCtxR (CWB L2 mkB) (KWB L2 mkB)) fe block nP) := by
  have h := hW T
  rw [hT] at h
  exact h

end ConLecheX86.F2.Compose.BelowTop.DeclStep
