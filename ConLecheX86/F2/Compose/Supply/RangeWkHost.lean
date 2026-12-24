import ConLecheX86.F2.Prove.Walk.RangeText
import ConLecheX86.F2.Compose.Supply.ForceSupply
import ConLecheX86.F2.Compose.Supply.LrSupplyAll
import ConLecheX86.F2.Compose.Supply.LrSupplyHost
import ConLecheX86.F2.Compose.Supply.WalkCallees
import ConLecheX86.F2.Prove.Walk.WnClear
import ConLecheX86.F2.Prove.Walk.WnGText
import ConLecheX86.Hand.Memo.RangeMeets

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View (WholeLaws)
open ConLecheX86.F2.Prove.Head

namespace ConLecheX86.F2.Compose.Supply.ForceSupply

/-- **`inst_rev_range_c` over the numbered walk at the bridges' view**, on every host of the text. -/
theorem range_wk [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] : RangeWk := by
  intro en st0 i0 g dd lows
  obtain ⟨_, p_ir⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  obtain ⟨_, p_app⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, p_lam⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, p_pi⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, p_bv⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, p_let⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, p_prj⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, p_ww⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  rw [← ConLecheX86.F2.Prove.Kept.MemoTable.imT0E_eq]
  exact ConLecheX86.F2.Prove.Walk.Range.rangeS_meets_text p_ir
    (ConLecheX86.F2.Compose.Supply.StepWalk.calleesM_wk p_app p_lam p_pi p_bv p_let p_prj p_ww i0 st0) g en dd lows

/-- **The knot of the three on every host of the text**, from the walks under `inst_lr`. -/
theorem force_of_walks [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]
    (w : ConLecheX86.F2.Compose.Supply.LrSupply.Walks) (M : LMap) {L2 : Lim2} (L : WholeLaws L2) :
    ∀ n, (forceC GdS LvS ConLecheX86.F2.Prove.F7.InstLr.lrH (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (ConLecheX86.F2.Compose.Bridge.RangeTabK.wmW M L) n).Meets 0
        (Kraken.Labels.label! "wm_force") ∧
      (instC GdS LvS ConLecheX86.F2.Prove.F7.InstLr.lrH (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (ConLecheX86.F2.Compose.Bridge.RangeTabK.wmW M L) n).Meets 0
        (Kraken.Labels.label! "wm_inst") ∧
      (instLC GdS LvS ConLecheX86.F2.Prove.F7.InstLr.lrH (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (ConLecheX86.F2.Compose.Bridge.RangeTabK.wmW M L) n).Meets 0
        (Kraken.Labels.label! "wm_inst_l") :=
  force_supply range_wk M L (ConLecheX86.F2.Compose.Supply.LrSupply.lrK_whole M L
    (ConLecheX86.F2.Compose.Supply.LrSupply.places_of_host (ro := ConLecheX86.Text.Version37.rodata)) w (by lia))

end ConLecheX86.F2.Compose.Supply.ForceSupply
