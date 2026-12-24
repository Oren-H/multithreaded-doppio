import ConLecheX86.F2.Compose.Supply.RunSupplyHot
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Prove.Head.WmHeadText

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Model ConLecheX86.Link.Head
open ConLecheX86.Prove.F11.ExtKeep.Knot (KnotKeepsX)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View.WholeM (wholeKView)
open ConLecheX86.F2.Prove.Head

namespace ConLecheX86.F2.Compose.Supply.RunSupply

/-- **What the making of a head form calls**, on every host of the whole text. -/
theorem hot_text [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] (M : LMap) (V : ConLecheX86.F2.Compose.Views) {n : Nat}
    (hb : KnotBelow (KView.withEnv (wholeKView M V.WL)) (KnotWc.Km V.L2) (n + 1)) (hK : ∀ fe e, KnotKeepsX (KnotWc.Km V.L2 fe n e))
    (y : KArgs (KView.withEnv (wholeKView M V.WL)) RunA) : HotCallees (wholeKView M V.WL) (KnotWc.Km V.L2) wmF n y := by
  obtain ⟨_, p⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_wm_head
  exact hot_whole M V (by rw [WmHead.code_eq_text]; exact p) hb hK y

end ConLecheX86.F2.Compose.Supply.RunSupply
