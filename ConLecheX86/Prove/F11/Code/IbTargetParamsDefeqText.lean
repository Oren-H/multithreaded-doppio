import ConLecheX86.Prove.F11.Code.IbTargetParamsDefeq
import ConLecheX86Text.IbTpd1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.Code.IbTargetParamsDefeq

set_option maxRecDepth 16384 in
/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.IbTpd1.fn.ib_target_params_defeq := by rfl

end ConLecheX86.Prove.F11.Code.IbTargetParamsDefeq
