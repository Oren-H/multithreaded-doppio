import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.F7.G7eCode

open Kraken.X64

namespace ConLecheX86.F2.Prove.F7

set_option maxRecDepth 100000 in
/-- The blocks are the text's (the kernel compares the two terms). -/
theorem DefeqStuck.code_eq_text : DefeqStuck.code = ConLecheX86.Text.Version26.fn.defeq_stuck := by rfl

end ConLecheX86.F2.Prove.F7
