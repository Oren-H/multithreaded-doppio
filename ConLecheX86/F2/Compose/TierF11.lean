import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Compose.TierNoRO
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Compose.Views

open Kraken.X64

open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Compose.Tier

noncomputable abbrev theColdM3 (L2 : Lim2) :
    ConLecheX86.Model.ColdI (ConLecheX86.Model.knotCoreF2 L2 (ConLecheX86.Model.knotBodiesF2 L2)) :=
  ConLecheX86.Model.theColdF2 (ConLecheX86.Model.knotCoreF2 L2 (ConLecheX86.Model.knotBodiesF2 L2))
    (ConLecheX86.Model.thePinArmsF2 (ConLecheX86.Model.knotCoreF2 L2 (ConLecheX86.Model.knotBodiesF2 L2)))

noncomputable def theTier [X86WP.XHost] {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ConLecheX86.F2.Prove.F11.TierI where
  V := ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.wholeKView L)
  K := ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)
  I := ConLecheX86.Model.Arms.indCtx (ConLecheX86.Model.knotCoreF2 L2 (ConLecheX86.Model.knotBodiesF2 L2)) (theColdM3 L2)
  I_eq := (ConLecheX86.F2.Prove.F11.indCtxK_model L2 (ConLecheX86.Model.knotBodiesF2 L2) (theColdM3 L2)).symm
  cells_noRO := kcells_noRO L

@[simp] theorem theTier_V [X86WP.XHost] {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    (theTier L).V = ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.wholeKView L) := rfl

@[simp] theorem theTier_K [X86WP.XHost] {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    (theTier L).K = ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2) := rfl

end ConLecheX86.F2.Compose.Tier
