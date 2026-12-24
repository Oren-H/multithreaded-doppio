import ConLecheX86.Prove.Nat.GcdLimbsCode
import ConLecheX86Text.Node1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.Nat.GcdLimbs

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Node1.fn.nat_gcd_limbs := by rfl

end ConLecheX86.Prove.Nat.GcdLimbs
