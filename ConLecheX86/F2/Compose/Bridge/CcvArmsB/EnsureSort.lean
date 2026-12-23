import ConLecheX86.Compose.Bridge.CcvArmsB.EnsureSort
import ConLecheX86.Prove.F9.ArmsWholeStated
import ConLecheX86.Prove.F9.EnsureSort
import ConLecheX86.Compose.Bridge.B13
import ConLecheX86.Compose.OuterKeep
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.OuterPins
import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Core2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Compose.OuterKeep

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)
open ConLecheX86.Model.Layout (W_END)

namespace ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSort
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

section
variable [XHost] {L2 : ConLecheX86.Model.Lim2} (O : Outer L2)

/-! ## 1. What the bridge needs of the arms' view and of the outer areas -/

def OuterKeepCore : Prop :=
  ConLecheX86.F2.Compose.OuterAll.KeepAcross O ConLecheX86.F2.Compose.OuterAll.PinsSame

/-! ## 2. The knot's view at the whole view, and the call's ghost -/

/-- The state after a core call. -/
def stepS (σ : St L2) (c : RState) : St L2 := { σ with core := c }

/-! ## 3. The refinement obligations at one entry -/

/-! ## 4. The bridge -/

end

end ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSort
