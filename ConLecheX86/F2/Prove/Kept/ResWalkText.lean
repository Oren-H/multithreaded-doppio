import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.Kept.ResWalkCode

open Kraken.X64

namespace ConLecheX86.F2.Prove.Kept.Fresh

/-- The blocks are the text of `res_walk.s`. -/
theorem rwCode_eq_text : rwCode = ConLecheX86.Text.Version14.fn.res_walk := by rfl

end ConLecheX86.F2.Prove.Kept.Fresh
