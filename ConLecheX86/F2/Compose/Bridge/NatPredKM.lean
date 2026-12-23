import ConLecheX86.F2.Compose.Supply.PartOffset
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86Text.F2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)
open ConLecheX86.F2.Prove.View (WholeLaws)

namespace ConLecheX86.F2.Compose.Bridge.NatKM

variable [XHost]

/-- **The `nat_pred` lift at the whole view, over the map**, relative to the nat link over the map. -/
theorem natPredK_wholeM
    (natKLinkWhole : ∀ (M : LMap) {L0 : Nat}, M.Is L0 → ∀ {L2 : Lim2} (L : WholeLaws L2),
      ConLecheX86.F2.Compose.Bridge.NatK.NatKLink (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
    (M : LMap) {L0 : Nat} (hM : M.Is L0) {L2 : Lim2} (L : WholeLaws L2) {d nd : Nat} (hd : d ≤ nd)
    {e : Int64} (h : ConLecheX86.F2.Prove.Nat.Node.predC.Meets d e) :
    (ConLecheX86.F2.Prove.F7.Offset.natPredC (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 e :=
  ConLecheX86.F2.Compose.Supply.Part76.natPredK_of_predC (natKLinkWhole M hM L) hd h

end ConLecheX86.F2.Compose.Bridge.NatKM
