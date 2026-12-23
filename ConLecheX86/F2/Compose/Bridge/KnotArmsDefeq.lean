import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.Compose.Bridge.KnotArmsDefeq
import ConLecheX86.F2.Compose.Bridge.KnotArms
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F9.ArmsWholeStated
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.F2.Prove.View (WholeLaws)
open ConLecheX86.F2.Compose.Bridge.KnotArms (KV AY stepS KnotView OuterKeepCore knotView lift)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)

namespace ConLecheX86.F2.Compose.Bridge.KnotArmsDefeq

open ConLecheX86.F2.Prove.F9.Arms ConLecheX86.F2.Prove.F9.Arms.Whole
open ConLecheX86.Model.Arms (liftC)

section
variable [XHost] {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) {l : Int64}

/-- The knot's model of `defeq` at the knot of the arms' core (`theKnot L2 (knotBodiesF2 L2)`, the Views'
`V.Knot`) and rank `fuelTop`. -/
noncomputable def defeqM (L2 : Lim2) (x : ConLecheX86.Prove.F7.HHD) (fe : EnvV) (e : Bool) : RM Bool :=
  (ConLecheX86.F2.Prove.F7.theKnot L2 (ConLecheX86.Model.knotBodiesF2 L2) fe ConLecheX86.Prove.F7.fuelTop e).defeq x.d x.a x.b

end

end ConLecheX86.F2.Compose.Bridge.KnotArmsDefeq
