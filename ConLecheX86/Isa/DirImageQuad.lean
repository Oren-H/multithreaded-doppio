import ConLecheX86.Check.Statement2
import ConLecheX86.Isa.DirImageBytes

open Kraken.X64

namespace ConLecheX86.Check

/-- A `.quad` of a literal is the literal's eight little-endian bytes, at every address and under every label
assignment. -/
theorem dirImage_word_int64 [Kraken.Labels] (w a : Int64) :
    dirImage (.word 8 (.int64 w)) a = (Int.toBytes 8 w.toInt).map (·.toBitVec) :=
  dirImage_word_int64_at 8 w a

end ConLecheX86.Check
