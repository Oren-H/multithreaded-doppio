import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFormerTy
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFormerTy

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.Code

set_option maxRecDepth 16384 in
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_class_former_ty := by rfl

end ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFormerTy
