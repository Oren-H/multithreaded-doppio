import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Bridge.AbsKnot
import ConLecheX86.F2.Compose.Bridge.RangeTabK
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Compose.Supply.AsksWhole
import ConLecheX86.F2.Models.Head.Safe
import ConLecheX86.F2.Prove.F7.InstLrLink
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
theorem places {k : Nat} [XHost] (h : XInfixAt ConLecheX86.Text.Version30.fn.wm_run k) :
    (∃ k1, XInfixAt WmCode.code_wm_force k1) ∧ (∃ k2, XInfixAt WmCode.code_wm_inst k2) ∧ (∃ k3, XInfixAt WmCode.code_wm_inst_l k3) := by
  rw [← WmCode.code_eq_text] at h
  have h1 := infix_append_right h
  have h2 := infix_append_right h1
  have h3 := infix_append_right h2
  exact ⟨⟨_, infix_append_left h⟩, ⟨_, infix_append_left h2⟩, ⟨_, infix_append_left h3⟩⟩

/-- **`inst_rev_range_c`'s contract over the numbered walk at the bridges' view**, with values of an earlier walk in front (`lows`). -/
def RangeWk [XHost] : Prop := ∀ (st0 : Store) (i0 : ConLecheX86.Prove.Store.StoreTImg) (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat) (lows : List (BitVec 32)),
  (ConLecheX86.F2.Prove.Walk.Wn.rangeSC (ConLecheX86.F2.Prove.Kept.MemoTable.imT0 (ConLecheX86.F2.Compose.Bridge.AbsKnot.viewA i0 st0) g) 16 dd lows).Meets dd
    (Kraken.Labels.label! "inst_rev_range_c")

/-- **The knot of the three at the whole view.** -/
theorem force_supply [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
    (hW : RangeWk) (M : LMap) {L2 : Lim2} (L : WholeLaws L2)
    (hLr : (lrK LvS ConLecheX86.F2.Prove.F7.InstLr.lrH (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) 65536).Meets 0 (Kraken.Labels.label! "inst_lr")) :
    ∀ n, (forceC GdS LvS ConLecheX86.F2.Prove.F7.InstLr.lrH (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (ConLecheX86.F2.Compose.Bridge.RangeTabK.wmW M L) n).Meets 0
        (Kraken.Labels.label! "wm_force") ∧
      (instC GdS LvS ConLecheX86.F2.Prove.F7.InstLr.lrH (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (ConLecheX86.F2.Compose.Bridge.RangeTabK.wmW M L) n).Meets 0
        (Kraken.Labels.label! "wm_inst") ∧
      (instLC GdS LvS ConLecheX86.F2.Prove.F7.InstLr.lrH (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (ConLecheX86.F2.Compose.Bridge.RangeTabK.wmW M L) n).Meets 0
        (Kraken.Labels.label! "wm_inst_l") := by
  obtain ⟨_, p⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version30.rodata) ConLecheX86.F2.Compose.Placed3.inf3_wm_run
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩⟩ := places p
  have hN := ConLecheX86.F2.Compose.Bridge.RangeTabK.rangeNK_of_tab M L hW 65536 (by lia) (by unfold ConLecheX86.Prove.F7.cStackSlack; lia)
  have hS := ConLecheX86.F2.Compose.Bridge.RangeTabK.rangeShK_of_tab M L hW 65536 (by lia) (by unfold ConLecheX86.Prove.F7.cStackSlack; lia)
  exact force_knot h1 h2 h3 relOK_safe (fun h => h.2) ConLecheX86.F2.Prove.F7.InstLr.lrOK_lrH 65536 (Nat.le_refl _) hN
    (AsksWhole.rangeBig_of M L 65536 hN) (AsksWhole.rangeSh_of M L 65536 hS) (AsksWhole.lrK_of M L 65536 hLr)

end ConLecheX86.F2.Compose.Supply.ForceSupply
