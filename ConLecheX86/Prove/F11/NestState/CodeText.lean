import ConLecheX86.Prove.F11.NestState.Code
import ConLecheX86Text.F11Nest1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.NestState.Code

set_option maxRecDepth 16384 in
/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F11Nest1.fn.ib_nest_state := by rfl

end ConLecheX86.Prove.F11.NestState.Code
