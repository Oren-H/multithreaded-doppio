import ConLecheX86.Prove.F11.G4T.Code.IbClassMinorSlot
import ConLecheX86Text.F11G4T1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.G4T.Code.IbClassMinorSlot

set_option maxRecDepth 16384 in
/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F11G4T1.fn.ib_class_minor_slot := by rfl

end ConLecheX86.Prove.F11.G4T.Code.IbClassMinorSlot
