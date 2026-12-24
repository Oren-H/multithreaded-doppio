import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetOutsideInst
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetOutsideInst

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.Code

set_option maxRecDepth 16384 in
/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_target_outside_inst := by rfl

end ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetOutsideInst
