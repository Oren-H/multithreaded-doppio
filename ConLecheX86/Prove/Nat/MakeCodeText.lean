import ConLecheX86.Prove.Nat.MakeCode
import ConLecheX86Text.Node1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.Nat.Make

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Node1.fn.nat_make := by rfl

end ConLecheX86.Prove.Nat.Make
