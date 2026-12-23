import ConLecheX86.Compose.TierNoRO
import ConLecheX86.Prove.F11.StreamForm
import ConLecheX86.M4a.Real
import ConLecheX86.Compose.Views

open Kraken.X64

open X86WP
open ConLecheX86.Prove.View

namespace ConLecheX86.Compose.Tier

/-- The cold checks of the checker the proofs are about: the ones `theModel` builds. -/
abbrev theColdM3 : ConLecheX86.Model.ColdI (ConLecheX86.Model.knotCore ConLecheX86.Model.m3Bodies) :=
  ConLecheX86.Model.theCold (ConLecheX86.Model.knotCore ConLecheX86.Model.m3Bodies)
    (ConLecheX86.Model.thePinArms (ConLecheX86.Model.knotCore ConLecheX86.Model.m3Bodies))

/-- **The composition's F11 tier.** -/
def theTier [XHost] (L : WholeLaws) : ConLecheX86.Prove.F11.TierI where
  V := ConLecheX86.Prove.F7.KView.withEnv (wholeKView L)
  K := ConLecheX86.Prove.F7.theKnot ConLecheX86.Model.m3Bodies
  I := ConLecheX86.Model.Arms.indCtx (ConLecheX86.Model.knotCore ConLecheX86.Model.m3Bodies) theColdM3
  I_eq := (ConLecheX86.Prove.F11.indCtxK_model ConLecheX86.Model.m3Bodies theColdM3).symm
  cells_noRO := kcells_noRO L

@[simp] theorem theTier_V [XHost] (L : WholeLaws) :
    (theTier L).V = ConLecheX86.Prove.F7.KView.withEnv (wholeKView L) := rfl

@[simp] theorem theTier_K [XHost] (L : WholeLaws) :
    (theTier L).K = ConLecheX86.Prove.F7.theKnot ConLecheX86.Model.m3Bodies := rfl

theorem theTier_V_whole [XHost] (L : WholeLaws) : (theTier L).V = wholeKView L := rfl

/-- The tier of the composition's views. -/
def tierOf [XHost] (V : ConLecheX86.Compose.Views) : ConLecheX86.Prove.F11.TierI := theTier V.WL

theorem tierOf_V [XHost] (V : ConLecheX86.Compose.Views) : (tierOf V).V = V.K7 := rfl

end ConLecheX86.Compose.Tier
