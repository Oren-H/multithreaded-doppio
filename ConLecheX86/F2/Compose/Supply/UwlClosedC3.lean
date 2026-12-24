import ConLecheX86.F2.Compose.Supply.HeadWhole
import ConLecheX86.F2.Compose.Supply.UwlSupplyC3
import ConLecheX86.F2.Compose.Supply.LrSupplyHost
import ConLecheX86.F2.Compose.Supply.LrSupplyWalk
import ConLecheX86.F2.Compose.Supply.LrSupplyAll
import ConLecheX86.F2.Compose.Supply.KnotC3

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Model ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View.WholeM (wholeKView)
open ConLecheX86.F2.Prove.Head
open ConLecheX86.F2.Compose (Views)

namespace ConLecheX86.F2.Compose.Supply.UwlClosedC3

variable [XHost] [HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata]

/-- **`wm_run` at the ranks below, at every map.** -/
theorem wmRunAt_c3 (M : LMap) {Lb : Nat} (hM : M.Is Lb) (V : Views) : KnotC3.WmRunAt M V := by
  refine ⟨0, by decide, fun f hb => ?_⟩
  cases f with
  | zero =>
    obtain ⟨_, p⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.Placed3.inf3_wm_run
    obtain ⟨⟨_, h1⟩, -, -⟩ := HeadWhole.places p
    exact wm_run_base (W := wholeKView M V.WL) (ConLecheX86.F2.Compose.Bridge.RangeTabK.wmW M V.WL) h1 (roomOK (ConLecheX86.F2.Prove.View.WholeM.wholeStk M V.WL))
  | succ f => exact (HeadWhole.head_whole M hM V hb).1 (f + 1) 0 (Nat.succ_pos f) (Nat.le_succ _)

/-- **`unfold_whnf_c` at the ranks below, at every map.** -/
theorem huwl_c3 (M : LMap) {Lb : Nat} (hM : M.Is Lb) (V : Views) (n : Nat)
    (hb : KnotBelow (KView.withEnv (wholeKView M V.WL)) (KnotWc.Km V.L2) (n + 1)) :
    (Loop.uwlC (KView.withEnv (wholeKView M V.WL)) (KnotWc.Km V.L2) (UWm V.L2) n 4096).Meets 0 (Kraken.Labels.label! "unfold_whnf_c") := by
  obtain ⟨_, p_ir⟩ := HostOf.placed (ro := ConLecheX86.Text.Version37.rodata) ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  exact UwlSupply.uwl_c3 M V (KnotWc.Km V.L2) (nc := 0) (Nat.le_refl _) (by decide) (by decide)
    (LrSupply.instLrK_whole M V.WL (LrSupply.places_of_host (ro := ConLecheX86.Text.Version37.rodata)) (LrSupply.walks_of_place p_ir))
    ((HeadWhole.head_whole M hM V hb).2.2.1 n 0 (Nat.le_refl n))
    (hb n (Nat.lt_succ_self n)).whnfCore

end ConLecheX86.F2.Compose.Supply.UwlClosedC3
