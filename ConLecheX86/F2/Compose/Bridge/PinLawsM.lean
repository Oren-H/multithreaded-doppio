import ConLecheX86.F2.Compose.Bridge.PinLaws
import ConLecheX86.F2.Prove.View.WholeM

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.View
open X86WP X86WP.Heap
open ConLecheX86.F2.Compose.Bridge.PinLaws (PinsLawWF pinsLawWF_of_hOK boolPinsLawWF_of_hOK)

namespace ConLecheX86.F2.Compose.Bridge.PinLawsM

variable [X86WP.XHost]

theorem pinsLawWF_wholeM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) S B x)) :
    PinsLawWF ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.declPins
      (ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) K I hI hN) :=
  pinsLawWF_of_hOK _ (fun _ _ _ h => h)

theorem boolPinsLawWF_wholeM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) S B x)) :
    PinsLawWF ConLecheX86.Prove.F11.Drv.boolPins
      (ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) K I hI hN) :=
  boolPinsLawWF_of_hOK _ (fun _ _ _ h => h)

theorem pinsLaw_wholeM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) S B x)) :
    ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.PinsLaw
      (ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) K I hI hN) :=
  ConLecheX86.F2.Compose.Bridge.PinLaws.pinsLawWF2_of_WF (pinsLawWF_wholeM M L K I hI hN)

theorem boolPinsLaw_wholeM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, SepProp.NoRO (ConLecheX86.F2.Prove.F7.KCells
      (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) S B x)) :
    ConLecheX86.F2.Prove.F11.Drv.BoolPinsLaw
      (ConLecheX86.F2.Prove.F11.Drv.tierE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) K I hI hN) :=
  boolPinsLawWF_wholeM M L K I hI hN

end ConLecheX86.F2.Compose.Bridge.PinLawsM

/-! Axiom prints. -/
