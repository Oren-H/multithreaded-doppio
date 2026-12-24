import ConLecheX86.F2.Prove.F11.G4.Code.P5RecTysOk
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.G4.P5.CodeRto

set_option maxRecDepth 16384 in
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_class_rec_tys_ok := by rfl

end ConLecheX86.F2.Prove.F11.G4.P5.CodeRto
