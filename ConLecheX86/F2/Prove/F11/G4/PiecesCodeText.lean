import ConLecheX86.F2.Prove.F11.G4.PiecesCode
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP

namespace ConLecheX86.F2.Prove.F11.G4.PiecesCode

set_option maxRecDepth 100000 in
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_class_gen_pieces := by rfl

end ConLecheX86.F2.Prove.F11.G4.PiecesCode
