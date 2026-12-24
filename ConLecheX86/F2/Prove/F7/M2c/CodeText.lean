import ConLecheX86.F2.Prove.F7.M2c.Code
import ConLecheX86Text.Version29

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.M2c.Code

set_option maxRecDepth 20000 in
/-- The blocks are the reader's reading of the text. -/
theorem code_eq_text : code = ConLecheX86.Text.Version29.fn.major_to_ctor := by rfl

end ConLecheX86.F2.Prove.F7.M2c.Code
