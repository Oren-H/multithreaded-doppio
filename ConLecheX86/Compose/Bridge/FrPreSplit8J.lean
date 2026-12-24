import ConLecheX86.Compose.Bridge.FrPreSplitJ
import ConLecheX86.Compose.Bridge.FrPreSplit3M

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Layout
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F0.Layout (at' nb cellsAt zeroAreas)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F9.ClCheck (zbytes Wof Lof)
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK B mapOf)
open ConLecheX86.Prove.F9.FrPreLCellsM (ownCells)
open ConLecheX86.Compose.Bridge.FrPreIdsM (idWords idBytes)
open ConLecheX86.Prove.F9.FrPreWords (Words)
open ConLecheX86.Compose.Bridge.FrPreSplit (inT)
open ConLecheX86.Compose.Bridge.FrPreSplitM (Cells3 take hPre declPre)
open ConLecheX86.Compose.Bridge.FrPreSplit3M (orderPre)

namespace ConLecheX86.Compose.Bridge.FrPreSplit8J

/-! ## The two T9 takers -/

/-! ## The three size words and the stack area -/

/-- The offsets (and the tag) of the last pick: TAIL's size word, STRBUF's size word, the stack area. -/
def capOffsJ : List Nat := [S_HOISTIX_BYTES, S_PBUF_BYTES, S_STRBUF_BYTES, ConLecheX86.F2.Model.Layout.W_STACK_LO]

variable [XHost]

end ConLecheX86.Compose.Bridge.FrPreSplit8J

/-! ## The axioms of what this file adds -/
