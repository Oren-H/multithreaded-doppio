import ConLecheX86.F2.Compose.Supply.ForceSupply
import ConLecheX86.F2.Compose.Supply.LrSupplyAll
import ConLecheX86.F2.Compose.Supply.LrSupplyHost
import ConLecheX86.F2.Compose.Supply.LrSupplyWalk
import ConLecheX86.Hand.Memo.RangeMeets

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
theorem force_host [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] (M : LMap) {L2 : Lim2} (L : WholeLaws L2) :
    ∀ n, (forceC GdS LvS ConLecheX86.F2.Prove.F7.InstLr.lrH (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (ConLecheX86.F2.Compose.Bridge.RangeTabK.wmW M L) n).Meets 0
        (Kraken.Labels.label! "wm_force") ∧
      (instC GdS LvS ConLecheX86.F2.Prove.F7.InstLr.lrH (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (ConLecheX86.F2.Compose.Bridge.RangeTabK.wmW M L) n).Meets 0
        (Kraken.Labels.label! "wm_inst") ∧
      (instLC GdS LvS ConLecheX86.F2.Prove.F7.InstLr.lrH (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (ConLecheX86.F2.Compose.Bridge.RangeTabK.wmW M L) n).Meets 0
        (Kraken.Labels.label! "wm_inst_l") :=
  force_supply ConLecheX86.F2.Prove.Kept.RangeMF3.rangeMF3_meets_tab M L (by
    obtain ⟨_, p_ir⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
    exact ConLecheX86.F2.Compose.Supply.LrSupply.lrK_whole M L (ConLecheX86.F2.Compose.Supply.LrSupply.places_of_host (ro := ConLecheX86.Text.Version14.rodata))
      (ConLecheX86.F2.Compose.Supply.LrSupply.walks_of_place p_ir) (by omega))

end ConLecheX86.F2.Compose.Supply.ForceSupply
