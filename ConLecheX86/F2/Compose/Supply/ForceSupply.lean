import ConLecheX86.F2.Compose.Bridge.LrKnotL
import ConLecheX86.F2.Compose.Bridge.RangeTabK
import ConLecheX86.F2.Compose.Supply.StepWalk
import ConLecheX86.F2.Prove.Walk.TabTail
import ConLecheX86.Hand.Memo.RangeCuts
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.Head.InstLR
import ConLecheX86.F2.Prove.Head.WmTie

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View (WholeLaws)
open ConLecheX86.F2.Prove.Head

namespace ConLecheX86.F2.Compose.Supply.ForceSupply

/-- The three routines' places in the file of the head machine. -/
theorem places {k : Nat} [XHost] (h : XInfixAt ConLecheX86.Text.Version14.fn.wm_run k) :
    (∃ k1, XInfixAt WmCode.code_wm_force k1) ∧ (∃ k2, XInfixAt WmCode.code_wm_inst k2) ∧ (∃ k3, XInfixAt WmCode.code_wm_inst_l k3) := by
  rw [← WmCode.code_eq_text] at h
  have h1 := infix_append_right h
  have h2 := infix_append_right h1
  have h3 := infix_append_right h2
  exact ⟨⟨_, infix_append_left h⟩, ⟨_, infix_append_left h2⟩, ⟨_, infix_append_left h3⟩⟩

/-- **`inst_rev_range_m`'s generalised contract at the bridges' view.** -/
theorem rangeT_wk [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (hT : ConLecheX86.F2.Prove.Kept.RangeMF3.rangeMF3_meets_tab_stmt) (st0 : Store) (i0 : ConLecheX86.Prove.Store.StoreTImg)
    (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat) (lows : List (BitVec 32)) :
    (ConLecheX86.F2.Prove.Walk.Range.rangeTC (ConLecheX86.F2.Prove.Kept.MemoTable.imT (ConLecheX86.F2.Compose.Bridge.AbsKnot.viewA i0 st0) g) 0 dd lows).Meets dd
      (Kraken.Labels.label! "inst_rev_range_m") := by
  obtain ⟨_, p_ir⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_inst_rev_m
  obtain ⟨_, p_app⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, p_lam⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, p_pi⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, p_bv⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, p_let⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, p_prj⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, p_ww⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  have cal := ConLecheX86.F2.Compose.Supply.StepWalk.calleesM_wk p_app p_lam p_pi p_bv p_let p_prj p_ww i0 st0
  exact hT (ConLecheX86.F2.Prove.Walk.Range.memo_range_infix p_ir) cal (ConLecheX86.F2.Compose.Supply.StepWalk.walks_of_text p_ir cal) dd lows

/-- A table true for the values nearest to a top is true for more of them. -/
theorem tabGrow : TabGrow := fun A _ _ _ _ _ _ h1 h2 h3 h => ConLecheX86.F2.Prove.Walk.memoInv_hsBelow A h1 h2 h3 h

/-- **The knot of the three at the whole view.** -/
theorem force_supply [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (hT : ConLecheX86.F2.Prove.Kept.RangeMF3.rangeMF3_meets_tab_stmt) (M : LMap) {L2 : Lim2} (L : WholeLaws L2)
    (hLr : (lrK LvS ConLecheX86.F2.Prove.F7.InstLr.lrH (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) 65536).Meets 0 (Kraken.Labels.label! "inst_lr")) :
    ∀ n, (forceC GdS LvS ConLecheX86.F2.Prove.F7.InstLr.lrH (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (ConLecheX86.F2.Compose.Bridge.RangeTabK.wmW M L) n).Meets 0
        (Kraken.Labels.label! "wm_force") ∧
      (instC GdS LvS ConLecheX86.F2.Prove.F7.InstLr.lrH (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (ConLecheX86.F2.Compose.Bridge.RangeTabK.wmW M L) n).Meets 0
        (Kraken.Labels.label! "wm_inst") ∧
      (instLC GdS LvS ConLecheX86.F2.Prove.F7.InstLr.lrH (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (ConLecheX86.F2.Compose.Bridge.RangeTabK.wmW M L) n).Meets 0
        (Kraken.Labels.label! "wm_inst_l") := by
  obtain ⟨_, p⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_wm_run
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩⟩ := places p
  exact force_knot h1 h2 h3 relOK_safe (fun h => h.2) ConLecheX86.F2.Prove.F7.InstLr.lrOK_lrH 65536 (Nat.le_refl _)
    (ConLecheX86.F2.Compose.Bridge.RangeTabK.rangeNK_of_tab M L (rangeT_wk hT) 65536 (by omega) ConLecheX86.F2.Compose.Supply.StepWalk.dm0_slack)
    (ConLecheX86.F2.Compose.Bridge.RangeTabK.rangeShK_of_tab M L (rangeT_wk hT) 65536 (by omega) ConLecheX86.F2.Compose.Supply.StepWalk.dm0_slack) hLr tabGrow

end ConLecheX86.F2.Compose.Supply.ForceSupply
