import ConLecheX86.Isa.DirImageQuad

open Kraken.X64

namespace ConLecheX86.Compose.Value

/-- The eight little-endian bytes of a `.quad` literal (`dirImage`'s bytes of it). -/
def quadBytes (w : Int64) : List (BitVec 8) := (Int.toBytes 8 w.toInt).map (·.toBitVec)

/-- A `.quad` of a literal has the same bytes at every address and under every label assignment. -/
theorem dirImage_quad [Kraken.Labels] (w a : Int64) :
    ConLecheX86.Check.dirImage (.word 8 (.int64 w)) a = quadBytes w :=
  ConLecheX86.Check.dirImage_word_int64 w a

theorem quadBytes_length (w : Int64) : (quadBytes w).length = 8 := by
  simp [quadBytes, Int.toBytes_length]

end ConLecheX86.Compose.Value
