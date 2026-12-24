import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.Compose.Bridge.KnotArms
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Core2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F9.ArmsWholeStated
import ConLecheX86.F2.Prove.F10.B3Read
import ConLecheX86.F2.Compose.Views
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.F2.Prove.View (WholeImg WholeCells WholeRep WholeAcc WholeLaws wholeKView)
open ConLecheX86.Model.Layout (W_END)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd)

namespace ConLecheX86.F2.Compose.Bridge.KnotArms

open ConLecheX86.F2.Prove.F9.Arms ConLecheX86.F2.Prove.F9.Arms.Whole
open ConLecheX86.Model.Arms (liftC)

section
variable [XHost] {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) {l : Int64}

/-! ## 1. What the lift needs of the arms' view and of the outer areas -/

def OuterKeepCore (O : Outer L2) : Prop :=
  ∀ (S B : BitVec 64) (σ σ' : St L2) (o : O.O),
    (Store.Ext σ.rs.store σ'.rs.store ∧ σ'.pst = σ.pst ∧ σ'.pins = σ.pins ∧ σ'.inl = σ.inl) →
      ∃ o' : O.O, O.grows σ o σ' o' ∧ (O.cells S B σ o ⊢ O.cells S B σ' o')

open ConLecheX86.Compose.Bridge.KnotArms (ent_of_eq)

/-! ## 2. The knot's view at the whole view, and the call's ghost -/

/-- The knot's view at the whole view (the Views' `V.K7`). -/
abbrev KV (WL : WholeLaws L2) : ConLecheX86.F2.Prove.F7.KView :=
  ConLecheX86.F2.Prove.F7.KView.withEnv (wholeKView WL)

/-- A call's ghost from its fields. -/
abbrev AY {α : Type} (S B : BitVec 64) (d : DeclImg) (σ : St L2) (g : DG O) (lo : BitVec 64) (a : α) :
    AArgsR (armsWhole O L) α :=
  ⟨S, B, d, σ, g, lo, a⟩

/-- The state after a core call. -/
def stepS (σ : St L2) (c : RState) : St L2 := { σ with core := c }

/-! ## 3. The lift of any knot entry -/

/-! ## 4. `infer` -/

/-- The knot's model of `infer` (the slot `rsi` picks, here the `infer` slot), at the knot of the arms' core
`CW L2 = knotCoreF2 L2 (knotBodiesF2 L2)`: `theKnot L2 (knotBodiesF2 L2)`, the Views' `V.Knot`. -/
noncomputable def inferM (L2 : Lim2) (x : ConLecheX86.Prove.F7.HFD) (fe : EnvV) (e : Bool) : RM Handle :=
  if x.f then (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2) fe ConLecheX86.Prove.F7.fuelTop e).inferIO x.d x.i
  else (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2) fe ConLecheX86.Prove.F7.fuelTop e).infer x.d x.i

end

end ConLecheX86.F2.Compose.Bridge.KnotArms
