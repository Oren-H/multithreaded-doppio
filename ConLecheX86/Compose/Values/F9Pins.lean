import ConLecheX86.Prove.F9.PinsC.DivModPinCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9.PinsC

namespace ConLecheX86.Compose.Values.F9Pins

variable [XHost]

/-- The core's three store laws (`DivModPin.CoreLaws`, the one with the third law). -/
abbrev Laws (C : CoreI) : Prop := DivModPin.CoreLaws C

end ConLecheX86.Compose.Values.F9Pins
