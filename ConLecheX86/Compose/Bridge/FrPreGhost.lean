import ConLecheX86.Prove.F10.FrMainC
import ConLecheX86.Compose.Bridge.FrPreHcells
import ConLecheX86.Prove.F10.ResetIds
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F0.EntryLayoutSlices
import ConLecheX86.Prove.F9.FrPreLCells
import ConLecheX86.Compose.Values.FrPreDecl
import ConLecheX86.Prove.F10.PartOrder
import ConLecheX86.Prove.F0.LayoutSpec

open Kraken.X64

open X86WP
open ConLecheX86.Check (CallArgs bytesOf)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F0.Layout (at' img0)
open ConLecheX86.Model.Layout (W_TAIL C_BIH C_ARENA_WORDS)
open ConLecheX86.Prove.F10.BiInit (BiTabs)
open ConLecheX86.Prove.F1.PgView (lineF)
open ConLecheX86.Prove.F10.Hoist (hoistV)

namespace ConLecheX86.Compose.Bridge.FrPreGhost

/-- Every pinned step word is below `2 ^ 64` (a closed check of the table). -/
theorem biSteps_lt : ∀ w ∈ ConLecheX86.Model.Builtin.biSteps, w < 2 ^ 64 := by
  decide +kernel

variable [XHost]

/-! ## The fields, one `rfl` each -/

section Fields
variable (T : BiTabs) (vi : CallArgs → T.V.Img) (a : CallArgs)

end Fields

end ConLecheX86.Compose.Bridge.FrPreGhost

/-! ## The axioms of what this file adds -/
