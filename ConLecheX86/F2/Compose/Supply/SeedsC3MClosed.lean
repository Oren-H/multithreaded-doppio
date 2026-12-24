import ConLecheX86.F2.Compose.Bridge.RfvDoor
import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Supply.CbPsPortsM
import ConLecheX86.F2.Compose.Supply.RappCycleClosed
import ConLecheX86.F2.Compose.Closed.Part277d
import ConLecheX86.F2.Compose.F11Edges.Part273
import ConLecheX86.F2.Compose.F11Edges.PartRfv
import ConLecheX86.F2.Compose.Bridge.RfvG4
import ConLecheX86.F2.Compose.Bridge.RfvG4M
import ConLecheX86.F2.Compose.Bridge.RappKM
import ConLecheX86.F2.Prove.F11.RappRow

open Kraken.X64

open X86WP
open X86WP (XHost XInfixAt)
open ConLecheX86.Model (Lim2)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.SeedsC3MClosed

/-- **`ib_class_seeds_c3M` paid**: `hps_at`'s binder, with no hypothesis. -/
theorem ib_class_seeds_c3M_closed :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (LW : ConLecheX86.F2.Prove.View.WholeLaws L2)
      (T : ConLecheX86.F2.Prove.F11.TierI), T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M LW →
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat), 96 ≤ nd →
      (ConLecheX86.F2.Prove.F11.G4.P3.ClassSeeds.seedsC T L nd).Meets 0 (Kraken.Labels.label! "ib_class_seeds") := by
  intro _ _ M L2 LW T hV L nd h
  exact ConLecheX86.F2.Compose.Supply.CbPsPortsM.ib_class_seeds_c3M
    (fun T nd => ConLecheX86.F2.Compose.Bridge.RfvG4.replaceFVarsRK T nd)
    @ConLecheX86.F2.Compose.F11Edges.Part273.g4ReplaceAppsEC_of_replaceAppsK
    @ConLecheX86.F2.Compose.Bridge.RappTwoWays.replaceAppsK_of_door
    @ConLecheX86.F2.Compose.Bridge.RappTwoWays.rappDoor_of
    @ConLecheX86.F2.Compose.Supply.RappCycleClosed.h_rapp_closed
    @ConLecheX86.F2.Compose.F11Edges.PartRfv.g4ReplaceFVarsEC_of_replaceFVarsRK
    @ConLecheX86.F2.Compose.Bridge.RfvTwo.replaceFVarsRK_of_door
    @ConLecheX86.F2.Compose.Closed.Part277d.ib_replace_fvars_closed_of
    M LW T hV L nd h

end ConLecheX86.F2.Compose.Supply.SeedsC3MClosed
