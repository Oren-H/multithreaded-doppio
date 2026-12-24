import ConLecheX86.Compose.ValuePrelude
import ConLecheX86.Check.Statement2
import ConLecheX86.Prove.F1.Line
import ConLecheX86.Isa.DirImageQuad
import ConLecheX86.Compose.QuadBytes

open Kraken.X64

namespace ConLecheX86.F2.Compose.Value

open Kraken.X64.Parser
open ConLecheX86.Compose.Value (quadVal quadBytes)

/-- The index of the label `fr_main__prelude_text` in the cut's `.rodata` directives. -/
def preIdx : Nat := 1743

/-- The number of `.quad` words of the prelude's text. -/
def preWordCount : Nat := 1127

/-- The number of the prelude's bytes (the value of `fr_main__prelude_len`). -/
def preLen : Nat := 9014

end ConLecheX86.F2.Compose.Value
