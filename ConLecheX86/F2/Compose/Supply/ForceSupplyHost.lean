import ConLecheX86.F2.Compose.Supply.RangeWkHost
import ConLecheX86.F2.Compose.Supply.LrSupplyWalk

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View (WholeLaws)
open ConLecheX86.F2.Prove.Head

namespace ConLecheX86.F2.Compose.Supply.ForceSupply

/-- **The knot of the three on every host of the text.** -/
theorem force_host [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata] (M : LMap) {L2 : Lim2} (L : WholeLaws L2) :
    ∀ n, (forceC GdS LvS ConLecheX86.F2.Prove.F7.InstLr.lrH (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (ConLecheX86.F2.Compose.Bridge.RangeTabK.wmW M L) n).Meets 0
        (Kraken.Labels.label! "wm_force") ∧
      (instC GdS LvS ConLecheX86.F2.Prove.F7.InstLr.lrH (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (ConLecheX86.F2.Compose.Bridge.RangeTabK.wmW M L) n).Meets 0
        (Kraken.Labels.label! "wm_inst") ∧
      (instLC GdS LvS ConLecheX86.F2.Prove.F7.InstLr.lrH (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (ConLecheX86.F2.Compose.Bridge.RangeTabK.wmW M L) n).Meets 0
        (Kraken.Labels.label! "wm_inst_l") :=
  let ⟨_, p_ir⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  force_of_walks (ConLecheX86.F2.Compose.Supply.LrSupply.walks_of_place p_ir) M L

end ConLecheX86.F2.Compose.Supply.ForceSupply
