import ConLecheX86.Prove.F11.Blk.CrecMakeCode
import ConLecheX86Text.F11Crec1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.Blk.CrecMakeCode

set_option maxRecDepth 16384 in
/-- The blocks above are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F11Crec1.fn.ib_crec_make := by rfl

end ConLecheX86.Prove.F11.Blk.CrecMakeCode
