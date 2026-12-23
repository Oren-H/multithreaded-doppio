import ConLecheX86.Check.Statement2

open Kraken.X64

namespace ConLecheX86.Check

/-- **A data word of a literal is the literal's little-endian bytes at that width**, at every address and under
every label assignment: `interp!`'s `.int64` arm ignores the address range it is given. -/
theorem dirImage_word_int64_at [Kraken.Labels] (n : Nat) (w a : Int64) :
    dirImage (.word n (.int64 w)) a = (Int.toBytes n w.toInt).map (·.toBitVec) := rfl

end ConLecheX86.Check
