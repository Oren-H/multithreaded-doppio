import ConLecheX86.Prove.Nat.ShlCode
import ConLecheX86Text.Nat4

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.Nat.Shl

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Nat4.fn.nat_shl := by rfl

end ConLecheX86.Prove.Nat.Shl
