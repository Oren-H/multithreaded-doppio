import ConLecheX86.F2.Compose.Bridge.TwoWaysK
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Iota.PartsOfForms

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.Walk (testP)
open ConLecheX86.F2.Compose.Bridge.TwoWaysK (rmC_two)

namespace ConLecheX86.F2.Compose.Bridge.LiftTwo

variable [XHost] {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
  {nd k : Nat} (hk : XInfixAt (testP "lift_ln" "lift_loose" "lift_ln__door") k)
include hV hk

theorem liftLooseK_two (hA : (liftLooseK T nd).Meets 0 (Kraken.Labels.label! "lift_ln__door")) (hB : (liftLooseK T nd).Meets 0 (Kraken.Labels.label! "lift_loose")) :
    (liftLooseK T nd).Meets 0 (Kraken.Labels.label! "lift_ln") := rmC_two M L hV hk (fun _ _ _ _ h => h) hA hB

theorem liftLooseCK_two (hA : (ConLecheX86.F2.Prove.F11.Iota.PartsOf.liftLooseCK T nd).Meets 0 (Kraken.Labels.label! "lift_ln__door"))
    (hB : (ConLecheX86.F2.Prove.F11.Iota.PartsOf.liftLooseCK T nd).Meets 0 (Kraken.Labels.label! "lift_loose")) :
    (ConLecheX86.F2.Prove.F11.Iota.PartsOf.liftLooseCK T nd).Meets 0 (Kraken.Labels.label! "lift_ln") := rmC_two M L hV hk (fun _ _ _ _ h => h) hA hB

end ConLecheX86.F2.Compose.Bridge.LiftTwo
