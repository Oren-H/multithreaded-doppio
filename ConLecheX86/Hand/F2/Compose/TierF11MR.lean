import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.Hand.F2.Compose.TierF11R

open Kraken.X64

open X86WP X86WP.Heap SepProp

open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Compose.TierM

variable [X86WP.XHost]

/-- R copy of `theTierM` (the marking resolve step). -/
noncomputable def theTierMR (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) : ConLecheX86.F2.Prove.F11.TierI where
  V := ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
  K := ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2)
  I := ConLecheX86.Model.Arms.indCtxR (ConLecheX86.Model.knotCoreF2 L2 (ConLecheX86.Model.knotBodiesF2 L2))
    (ConLecheX86.F2.Compose.Tier.theColdM3 L2)
  I_eq := (ConLecheX86.F2.Prove.F11.indCtxK_modelR L2 (ConLecheX86.Model.knotBodiesF2 L2)
    (ConLecheX86.F2.Compose.Tier.theColdM3 L2)).symm
  cells_noRO := kcellsM_noRO M L

/-- R copy of `theTierM_K` (the marking resolve step). -/
@[simp] theorem theTierM_KR (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    (theTierMR M L).K = (ConLecheX86.F2.Compose.Tier.theTierR L).K := rfl

/-- R copy of `theTierM_I` (the marking resolve step). -/
@[simp] theorem theTierM_IR (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    (theTierMR M L).I = (ConLecheX86.F2.Compose.Tier.theTierR L).I := rfl

/-- R copy of `tierOfM` (the marking resolve step). -/
noncomputable def tierOfMR (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    ConLecheX86.F2.Prove.F11.TierI :=
  theTierMR M V.WL

/-- R copy of `tierOfM_V` (the marking resolve step). -/
theorem tierOfM_VR (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) :
    (tierOfMR M V).V =
      ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) := rfl

/-- R copy of `theTierM_V_whole` (the marking resolve step). -/
theorem theTierM_V_wholeR (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    (theTierMR M L).V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L := rfl

end ConLecheX86.F2.Compose.TierM
