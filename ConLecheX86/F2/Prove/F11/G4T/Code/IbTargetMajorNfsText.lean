import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs

set_option maxRecDepth 16384 in
/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_target_major_nfs := by rfl

end ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
