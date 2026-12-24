import ConLecheX86.F2.Prove.F7.Mask.MaskMeets
import ConLecheX86.F2.Prove.F7.Mask.MaskKeep
import ConLecheX86.F2.Prove.F7.Mask.MaskText

open Kraken.X64

open X86WP X86WP.Heap
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Link.Head
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.MaskTop

open ConLecheX86.F2.Prove.F7.Mask (MaskMeets walkC walkM)

/-- **The walk's code** stands behind `proj_mask`'s in the file. -/
theorem walk_placed [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.proj_mask k) : XInfixAt ConLecheX86.F2.Prove.F7.Mask.code (k + code.length) := by
  rw [code_eq_text] at hk
  exact hk.append_right

/-- **`proj_mask` meets its contract** where the walk meets its own at the view: 304 bytes of stack for the frame and the eight heads of the walk, `np` below them. -/
theorem proj_mask_of [XHost] {W : KView} (hs : W.Stk) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.proj_mask k) (np : Nat)
    (hw : (walkC (KView.withEnv W) walkM np maskLevels).Meets 0 (Kraken.Labels.label! "proj_mask_walk")) : MaskMeets (KView.withEnv W) (304 + np) := by
  rw [code_eq_text] at hk
  exact mask_meets hs hk.append_left (Nat.le_refl _) hw (fun _ x R ra t hS g b w => r_keep hs hk.append_left x R ra t hS g b w)

end ConLecheX86.F2.Prove.F7.MaskTop
