import ConLecheX86.Isa.RoImage
import ConLecheX86.Isa.DirImageBytes
import ConLecheX86Text.Checker5
import ConLecheX86.Prove.F10.BiInit.Defs

open Kraken.X64

open X86WP X86WP.Heap X86WP.Heap.SepProp
open ConLecheX86.Check ConLecheX86.Engine.RoImage
open X86WP (XHost)
open ConLecheX86.Engine (xhostOf)

namespace ConLecheX86.Compose.Bridge.FrAccBiRo

section Four

end Four

set_option maxRecDepth 100000 in
/-- The pinned table's sizes: 1170 step words, 317 string bytes. -/
theorem biSteps_length : ConLecheX86.Model.Builtin.biSteps.length = 1686 := by decide
set_option maxRecDepth 100000 in
theorem biStrs_length : ConLecheX86.Model.Builtin.biStrs.length = 391 := by decide

end ConLecheX86.Compose.Bridge.FrAccBiRo

/-! ## The axioms of what this file adds -/
