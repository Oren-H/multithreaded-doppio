import ConLecheX86.Prove.F9.ClCheckCapTierLawSm
import ConLecheX86.M4a.ModelAt
import ConLecheX86.Prove.F9.ClCheckCapLiveRetop
import ConLecheX86.Compose.Supply.PartOuterRetopAt

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws topW EnvCellsR RecLiveW fvW)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F0.Layout (cellsAt nb)
open ConLecheX86.Prove.Cap (Args reads inWords outWords scrBase scrMark)
open ConLecheX86.Compose.Supply.PartOuterRetopAt (OuterRetopAt)
open ConLecheX86.Compose.OuterCap (CapG CapPureM CapTie capCells capOuterM theOuterCM theOuterCM_cells smallBit_small)

namespace ConLecheX86.Prove.F9.ClCheckCap

section
variable [XHost] {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
  {preB : ByteArray} {ini : Nat → ConLecheX86.Model.Store → ConLecheX86.Model.RState}

omit [XHost] in
/-- Two pure facts in front of the second part of a separating conjunction. -/
theorem pure2_rightAt {P Y Z : SepProp} {a b : Prop} (ha : a) (hb : b) (h : P ⊢ Y ∗ Z) :
    P ⊢ Y ∗ (⌜a⌝ ∗ (⌜b⌝ ∗ Z)) := by
  rw [sepConj_pure_left_comm Y a, sepConj_pure_left_comm Y b]
  exact Entails.pure_right ha (Entails.pure_right hb h)

end

end ConLecheX86.Prove.F9.ClCheckCap
