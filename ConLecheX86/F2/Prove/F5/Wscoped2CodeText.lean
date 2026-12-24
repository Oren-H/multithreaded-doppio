import ConLecheX86.F2.Prove.F5.Wscoped2Code
import ConLecheX86Text.Version37

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F5.Wscoped2

set_option maxRecDepth 8192

/-- The blocks above are the reader's reading of the text's `wscoped.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version37.fn.wscoped := by rfl

end ConLecheX86.F2.Prove.F5.Wscoped2
