import ConLecheX86.Prove.F5.MkAppNC
import ConLecheX86.Prove.Store.AccGrow
import AsmRead
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.Prove.F7.WhnfCoreBase
import ConLecheX86.Compose.Bridge.Room
import X86WP.Heap.LendContract
import ConLecheX86.M3a.RedLink
import ConLecheX86.Prove.F7.UnfoldDefC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F7.UnfoldDef (AppNA)
open ConLecheX86.Compose.Bridge (withArea meets_area)

namespace ConLecheX86.Prove.F5.MkAppNK

open ConLecheX86.Prove.F5.MkAppN (Args mkAppNC cellAt)

local notation:70 a " ↦w* " l => ConLecheX86.Prove.Store.pointsToWords32 a l

/-! ## The model: `mkAppNW` is `Red.mkAppN`'s run -/

section Knot

variable [XHost]

end Knot

end ConLecheX86.Prove.F5.MkAppNK
