import ConLecheX86.Prove.F9.ArmsWholeStated
import ConLecheX86.Prove.F9.EnsureSort
import ConLecheX86.Compose.Bridge.B13
import ConLecheX86.Compose.OuterKeep
import ConLecheX86.Compose.Views

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F9.IfaceWhole
open ConLecheX86.Prove.View
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)
open ConLecheX86.Model.Layout (W_END)
open ConLecheX86.Compose.OuterAll (KeepAcross PinsSame)

namespace ConLecheX86.Compose.Bridge.CcvArmsB.EnsureSort

open ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9.Arms.Whole

section
variable [XHost] (O : Outer) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLaws rd room cap preB) {l : Int64}

/-! ## 1. What the bridge needs of the arms' view and of the outer areas -/

omit [XHost] in
/-- An equation as an entailment. -/
theorem ent_of_eq {P Q : SepProp} (h : P = Q) : P ⊢ Q := h ▸ entails_refl P

/-! ## 2. The knot's view at the whole view, and the call's ghost -/

/-! ## 3. The refinement obligations at one entry -/

/-! ## 4. The bridge -/

end

end ConLecheX86.Compose.Bridge.CcvArmsB.EnsureSort
