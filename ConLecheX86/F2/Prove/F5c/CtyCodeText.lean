import ConLecheX86.F2.Prove.F5c.CtyCode
import ConLecheX86Text.Version30

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F5c.CtyCode

set_option maxRecDepth 8192

theorem code_eq_text : code = ConLecheX86.Text.Version30.fn.const_ty_at := by rfl

end ConLecheX86.F2.Prove.F5c.CtyCode
