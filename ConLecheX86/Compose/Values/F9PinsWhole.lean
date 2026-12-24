import ConLecheX86.Compose.Values.F9Pins
import ConLecheX86.Compose.Views
import ConLecheX86.Prove.F9.ArmsWholeStated

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9.PinsC
open ConLecheX86.Compose.Values.F9Pins

namespace ConLecheX86.Compose.Values.F9PinsWhole

variable [XHost] (V : ConLecheX86.Compose.Views)

/-- The composition's arms view. -/
abbrev AW : ArmsI := ConLecheX86.Prove.F9.Arms.Whole.armsWhole V.O V.L

end ConLecheX86.Compose.Values.F9PinsWhole
