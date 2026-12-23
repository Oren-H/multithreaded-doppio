import ConLecheX86.Compose.Bridge.KnotArmsPc
import ConLecheX86.F2.Compose.Bridge.KnotArms
import ConLecheX86.F2.Compose.Bridge.MakerK
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Store.Link2
import ConLecheX86.M3a.RedLink
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.F2.Prove.View (WholeLaws wholeKView)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)
open ConLecheX86.F2.Compose.Bridge.KnotArms

namespace ConLecheX86.F2.Compose.Bridge.KnotArmsPc

open ConLecheX86.F2.Prove.F9.Arms ConLecheX86.F2.Prove.F9.Arms.Whole
open ConLecheX86.Model.Arms (liftC)
open ConLecheX86.Compose.Bridge.KnotArmsPc (lvlK coreEqv res012_of_ocode lzR)

section
variable [XHost] {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) {l : Int64}

/-! ## 1. `lvl_equiv` -/

/-- The knot's model (rank and tower unread): the models' copy `isEquivLHF2`. -/
noncomputable def eqvM (x : ConLecheX86.Prove.Lvl.Equiv.HH) (_ : EnvV) (_ : Bool) : RM (Option Bool) := isEquivLHF2 x.u x.v

/-! ## 2. `st_mk_lzero` -/

/-- The knot's model: the store's `mkLZero2` (`intern2 (.l .zero)`). -/
def lzM (_ : Unit) (_ : EnvV) (_ : Bool) : RM Handle := Red.runW (·.mkLZero2)

/-- The knot's signature: no arguments, the arms' need. -/
abbrev lzSig : ConLecheX86.Prove.F7.KSig Unit Handle :=
  { regs := fun _ _ _ => True, res := lzR, need := calleeNeed }

end

end ConLecheX86.F2.Compose.Bridge.KnotArmsPc
