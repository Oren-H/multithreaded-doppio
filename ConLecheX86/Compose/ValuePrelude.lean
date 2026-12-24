import ConLecheX86.Check.Statement2
import ConLecheX86.Prove.F1.Line
import ConLecheX86.Isa.DirImageQuad
import ConLecheX86.Compose.QuadBytes
import AsmRead

open Kraken.X64

namespace ConLecheX86.Compose.Value

open Kraken.X64.Parser

/-- The value of a `.quad` literal. -/
def quadVal : Directive → Option Int64
  | .word 8 (.int64 i) => some i
  | _ => none

end ConLecheX86.Compose.Value
