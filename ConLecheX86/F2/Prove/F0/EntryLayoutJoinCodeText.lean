import ConLecheX86.F2.Prove.F0.EntryLayoutJoinCode
import ConLecheX86Text.Version29

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.F2.Prove.F0.LayoutJoin

set_option maxRecDepth 100000 in
/-- The block is the reader's reading of the text's `entry_layout.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version29.fn.entry_layout := by rfl

end ConLecheX86.F2.Prove.F0.LayoutJoin
