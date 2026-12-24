import ConLecheX86.Prove.F1.PaIndResC
import ConLecheX86.Prove.F1.PiValidate
import ConLecheX86.Prove.F1.DeclView

open Kraken.X64

namespace ConLecheX86.Prove.F1.PaInd

/-- The reservation: `rbx` (8), a call's return cell (8), the deepest callee's 96 (`pi_validate`). -/
abbrev D : Nat := 112

end ConLecheX86.Prove.F1.PaInd
