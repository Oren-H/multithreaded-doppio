import ConLecheX86.F2.Prove.Walk.AbsCode
import ConLecheX86Text.Version30

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Walk.AbsCode

set_option maxRecDepth 8192

/-- The blocks are the reader's reading of `abs_range.s` in the text. -/
theorem code_eq_text : code = ConLecheX86.Text.Version30.fn.abs_range := by rfl

end ConLecheX86.F2.Prove.Walk.AbsCode
