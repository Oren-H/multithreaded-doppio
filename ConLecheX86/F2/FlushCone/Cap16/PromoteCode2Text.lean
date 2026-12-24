import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86Text.Version30

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Cap16.Code

open_if_ns ConLecheX86.Prove.Cap16.Code ConLecheX86.Prove.Cap16 ConLecheX86.Prove

set_option maxRecDepth 100000 in
/-- The blocks above are the reader's reading of the frozen text's `cap_promote.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version30.fn.cap_promote := by rfl

end ConLecheX86.F2.Prove.Cap16.Code
