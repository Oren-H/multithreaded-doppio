import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.F9.ArmsWholeStated
import ConLecheX86.F2.Prove.F9.PinsC.ReducePinIface
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.PinsC.DivModPinCuts
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.ReducePinIfaceR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.F1.Decl (DeclImg)

namespace ConLecheX86.F2.Compose.Values.F9PinsWhole

variable [XHost] (V : ConLecheX86.F2.Compose.Views)

/-- The composition's arms view. -/
noncomputable abbrev AW : ConLecheX86.F2.Prove.F9.Arms.ArmsIR := ConLecheX86.F2.Prove.F9.Arms.Whole.armsWhole V.O V.LR

end ConLecheX86.F2.Compose.Values.F9PinsWhole
