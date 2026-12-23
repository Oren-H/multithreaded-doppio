import ConLecheX86.F2.Compose.Bridge.NatPredKM
import ConLecheX86.F2.Compose.Bridge.NatKWholeM

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View (WholeLaws)

namespace ConLecheX86.F2.Compose.Bridge.NatKM

variable [XHost]

theorem natPredK_wholeM_closed (M : LMap) {L0 : Nat} (hM : M.Is L0) {L2 : Lim2} (L : WholeLaws L2)
    {d nd : Nat} (hd : d ≤ nd) {e : Int64} (h : ConLecheX86.F2.Prove.Nat.Node.predC.Meets d e) :
    (ConLecheX86.F2.Prove.F7.Offset.natPredC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 e :=
  natPredK_wholeM (fun M _ hM _ L => natKLinkWhole M hM L) M hM L hd h

end ConLecheX86.F2.Compose.Bridge.NatKM
