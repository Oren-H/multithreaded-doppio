import ConLecheX86.F2.Prove.Nat.PowDownCode
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Nat.PowDown

set_option maxRecDepth 8192

/-- The blocks are the reader's reading of `nat_pow_limbs.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.nat_pow_limbs := by rfl

end ConLecheX86.F2.Prove.Nat.PowDown
