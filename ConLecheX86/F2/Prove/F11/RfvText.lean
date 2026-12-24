import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.F11.RfvCode

open Kraken.X64

namespace ConLecheX86.F2.Prove.F11.RfvCode

set_option maxRecDepth 16384 in
theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.ib_replace_fvars := by rfl

end ConLecheX86.F2.Prove.F11.RfvCode
