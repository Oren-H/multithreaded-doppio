import ConLecheX86.Compose.Values.PartFrAcc
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.F10.BiInit.Defs

open Kraken.X64

set_option autoImplicit false
set_option maxRecDepth 100000

open X86WP ConLecheX86.Model ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout
open ConLecheX86.Prove.Store
open ConLecheX86.Compose ConLecheX86.Compose.Values.PartFrAcc
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK)
open ConLecheX86.Prove.F9.ClCheck.EL (ElOK)

namespace ConLecheX86.Prove.F10.BiInit.PartAcc

variable [XHost]

omit [XHost] in
/-- **Every table log the layout chooses is at most `C_TINT_MAXLOG`**, by `logOf`'s own clamp: the answer is a
`min` with `mx`, so the bound holds for every input length. -/
theorem log_le_max (y mn mx : Nat) : logOf y mn mx ≤ mx := Nat.min_le_right _ _

end ConLecheX86.Prove.F10.BiInit.PartAcc
