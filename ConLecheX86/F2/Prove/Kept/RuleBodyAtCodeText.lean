import ConLecheX86.F2.Prove.Kept.RuleBodyAtCode
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Kept.RBACode

set_option maxRecDepth 8192

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.rule_body_at := by rfl

end ConLecheX86.F2.Prove.Kept.RBACode
