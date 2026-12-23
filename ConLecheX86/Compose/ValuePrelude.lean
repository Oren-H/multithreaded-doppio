import ConLecheX86Text.Checker5
import ConLecheX86.Check.Statement2
import ConLecheX86.Prove.F1.Line
import ConLecheX86.Isa.DirImageQuad
import ConLecheX86.Compose.QuadBytes

open Kraken.X64

namespace ConLecheX86.Compose.Value

open Kraken.X64.Parser

/-- The index of the label `fr_main__prelude_text` in the cut's `.rodata` directives. -/
def preIdx : Nat := 1218

/-- The number of `.quad` words of the prelude's text. -/
def preWordCount : Nat := 1471

/-- The number of the prelude's bytes (the value of `fr_main__prelude_len`). -/
def preLen : Nat := 11765

/-- The 1,471 directives after the label. -/
def preDirs : Program := (ConLecheX86.Text.Checker5.rodata.drop (preIdx + 1)).take preWordCount

/-- The value of a `.quad` literal. -/
def quadVal : Directive → Option Int64
  | .word 8 (.int64 i) => some i
  | _ => none

/-- The prelude's words, as the text holds them. -/
def preWords : List Int64 := preDirs.filterMap quadVal

/-- **The prelude's bytes at the cut**: the first `preLen` bytes of the words at `fr_main__prelude_text`. -/
def prelude3 : List (BitVec 8) := (preWords.flatMap quadBytes).take preLen

end ConLecheX86.Compose.Value
