import ConLecheX86.F2.Compose.Values.ArmSplitM
import ConLecheX86.F2.Compose.ValueViewsMText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model (Lim2)
open ConLecheX86.Prove.F7 (KnotWords)
open ConLecheX86.Prove.F11 (IbRoom IbRoomOK)
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer St DG)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Values.ArmSplitM

variable [XHost] {L2 : Lim2}

/-- **`split` at the composition's views at a map**: `A := armsWhole M V.O V.L`, `T := tierOfM M V`,
`L := Drv.envLinkE (WholeM.wholeKView M V.WL)` at `V := ValueM.viewsAt M Lw hM`. -/
theorem split_viewsAt (hcIb : ∀ {M : LMap} {L : Nat}, M.Is L → M.cIb ≤ 2 ^ 30)
    (M : LMap) {Lw : Nat} (hM : M.Is Lw) (n : Nat) :
    ConLecheX86.F2.Compose.Values.ArmSplit.SplitTR
      (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).O
        (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).LR)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n))
      (ConLecheX86.F2.Prove.F11.Drv.envLinkE
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL))
      id (fun _ r => r) :=
  split_outerAt hcIb hM _ _

end ConLecheX86.F2.Compose.Values.ArmSplitM
