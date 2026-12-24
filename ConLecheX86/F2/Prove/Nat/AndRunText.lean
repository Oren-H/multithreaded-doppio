import ConLecheX86.F2.Prove.Nat.AndRun
import ConLecheX86Text.Version26

open Kraken.X64

namespace ConLecheX86.F2.Prove.Nat.AndRun

set_option maxRecDepth 1000000 in
/-- The listing is the text's `nat_and.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.nat_and := by rfl

end ConLecheX86.F2.Prove.Nat.AndRun
