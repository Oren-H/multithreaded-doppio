import ConLecheX86.F2.Compose.Bridge.TwoWaysK
import ConLecheX86.F2.Compose.Bridge.FvarRangeKM
import ConLecheX86.F2.Compose.Bridge.CbcXM
import ConLecheX86.F2.Compose.Bridge.FvbRangeKM
import ConLecheX86.F2.Compose.Bridge.FvbRangeIM

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.Walk (testP)
open ConLecheX86.F2.Compose.Bridge.TwoWaysK (rmC_two ibC_two)

namespace ConLecheX86.F2.Compose.Bridge.FvarTwo

variable [XHost] {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
  {nd k : Nat} (hnd : 112 ≤ nd)
  (hk : XInfixAt (testP "ib_fvar_range" "ib_fvar_range_b" "ib_fvar_range__door") k)
  (hA : ConLecheX86.F2.Prove.Walk.Whole.MeetsW (@ConLecheX86.F2.Prove.F11.G0.fvarRangeC _ RState T.I) (@ConLecheX86.F2.Prove.F11.G0.FvarRange.FvarDoor _ RState T.I) 0 (Kraken.Labels.label! "ib_fvar_range__door"))
  (hB : (@ConLecheX86.F2.Prove.F11.G0.fvarRangeBC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_fvar_range_b"))
include hV hnd hk hA hB

theorem fvarRangeK_two : (ConLecheX86.F2.Prove.F11.fvarRangeK T nd).Meets 0 (Kraken.Labels.label! "ib_fvar_range") :=
  have h := FvbRangeKM.fvarRangeK_wholeM M L T hV (nd := nd) (by lia) hB
  rmC_two M L hV hk (fun _ _ _ _ h => h) (FvarRangeKM.fvarRangeK_wholeM M L T hV hnd hA h) h

theorem fvarRangeIC_two : (ConLecheX86.F2.Prove.F11.G4.fvarRangeIC T nd).Meets 0 (Kraken.Labels.label! "ib_fvar_range") :=
  have h := FvbRangeIM.fvarRangeIC_wholeM M L T hV (nd := nd) (by lia) hB
  ibC_two M L hV hk (fun _ _ _ _ h => h) (CbcXM.fvarRangeIC_wholeM M L T hV hnd hA h) h

end ConLecheX86.F2.Compose.Bridge.FvarTwo
