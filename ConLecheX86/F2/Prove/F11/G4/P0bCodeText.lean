import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP

namespace ConLecheX86.F2.Prove.F11.G4.P0bCode

set_option maxRecDepth 100000 in
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_class_gen_rule := by rfl

end ConLecheX86.F2.Prove.F11.G4.P0bCode
