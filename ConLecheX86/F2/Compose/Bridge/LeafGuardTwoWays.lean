import ConLecheX86.F2.Compose.Bridge.LeafGuardBKM
import ConLecheX86.F2.Compose.Bridge.TwoWaysK

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model
open ConLecheX86.F2.Prove.Walk (testP)

namespace ConLecheX86.F2.Compose.Bridge.LeafGuardTwoWays

variable [XHost]

theorem leafGuardK_two {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {nd k : Nat}
    (hk : XInfixAt (testP "leaf_guard" "leaf_guard_b" "leaf_guard__door") k)
    (hA : (ConLecheX86.F2.Prove.F7.IotaB.leafGuardK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 (Kraken.Labels.label! "leaf_guard__door"))
    (hB : (ConLecheX86.F2.Prove.F7.IotaB.leafGuardK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 (Kraken.Labels.label! "leaf_guard_b")) :
    (ConLecheX86.F2.Prove.F7.IotaB.leafGuardK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 (Kraken.Labels.label! "leaf_guard") :=
  ConLecheX86.F2.Compose.Bridge.TwoWaysK.rmC_two M L rfl hk (fun _ _ _ _ h => h) hA hB

end ConLecheX86.F2.Compose.Bridge.LeafGuardTwoWays
