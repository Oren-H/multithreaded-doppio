import ConLecheX86.Prove.F11.StreamRulesCheckCode
import ConLecheX86Text.F11Stream1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.StreamRulesCheckCode

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F11Stream1.fn.ib_stream_rules_check := by rfl

end ConLecheX86.Prove.F11.StreamRulesCheckCode
