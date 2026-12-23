import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.Hand.Model.ResolveMark
import ConLecheX86.Hand.F2.Prove.F11.StreamFormR

open Kraken.X64

open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Compose.Tier

/-- R copy of `theTier` (the marking resolve step). -/
noncomputable def theTierR [X86WP.XHost] {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ConLecheX86.F2.Prove.F11.TierI where
  V := ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.wholeKView L)
  K := ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)
  I := ConLecheX86.Model.Arms.indCtxR (ConLecheX86.Model.knotCoreF2 L2 (ConLecheX86.Model.knotBodiesF2 L2)) (theColdM3 L2)
  I_eq := (ConLecheX86.F2.Prove.F11.indCtxK_modelR L2 (ConLecheX86.Model.knotBodiesF2 L2) (theColdM3 L2)).symm
  cells_noRO := kcells_noRO L

/-- R copy of `tierOf` (the marking resolve step). -/
noncomputable def tierOfR [X86WP.XHost] (V : ConLecheX86.F2.Compose.Views) : ConLecheX86.F2.Prove.F11.TierI :=
  theTierR V.WL

end ConLecheX86.F2.Compose.Tier
