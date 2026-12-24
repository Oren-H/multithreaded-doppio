import ConLecheX86.F2.Compose.Supply.LrSupplyAll
import ConLecheX86.F2.Compose.Supply.LrSupplyHost
import ConLecheX86.F2.Compose.Supply.LrSupplyWalk

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Supply.LrSupply

theorem instLrK_host [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    (ConLecheX86.F2.Prove.F7.InstLr.instLrK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)).Meets 0 (Kraken.Labels.label! "inst_lr") := by
  obtain ⟨_, p_ir⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version30.rodata) ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  exact instLrK_whole M L (places_of_host (ro := ConLecheX86.Text.Version30.rodata)) (walks_of_place p_ir)

end ConLecheX86.F2.Compose.Supply.LrSupply
