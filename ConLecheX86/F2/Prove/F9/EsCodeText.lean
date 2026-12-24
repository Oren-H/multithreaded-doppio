import ConLecheX86.F2.Prove.F9.EsCode
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F9.EsCode

set_option maxRecDepth 8192

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ensure_sort := by rfl

end ConLecheX86.F2.Prove.F9.EsCode
