import ConLecheX86.Prove.F9.PinListSpec
import ConLecheX86Text.F9A2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Model.Parse ConLecheX86.Link
open ConLecheX86.Prove.Store ConLecheX86.Prove.F9.Pin ConLecheX86.Prove.F9.PinsB ConLecheX86.Prove.F1.Decl

namespace ConLecheX86.Prove.F9.PinList

/-- The directives of the file after `pin_list_ok` (the functions `pin_link_ok` and `blk_member`). -/
def textRest : Program := ConLecheX86.Text.F9A2.fn.pin_list_ok.drop 221

set_option maxRecDepth 8192 in
/-- **The hand-written blocks are the reader's reading of the pinned text**: the function `pin_list_ok` is its first 221 directives. -/
theorem code_in_text : ConLecheX86.Text.F9A2.fn.pin_list_ok = code ++ textRest := by rfl

end ConLecheX86.Prove.F9.PinList
