import ConLecheX86.F2.Prove.Walk.LiftCode
import ConLecheX86Text.Version30

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Walk.LiftCode

set_option maxRecDepth 8192

theorem code_eq_text : code = ConLecheX86.Text.Version30.fn.lift_loose := by rfl

end ConLecheX86.F2.Prove.Walk.LiftCode
