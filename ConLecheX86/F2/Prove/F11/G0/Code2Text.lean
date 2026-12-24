import ConLecheX86.F2.Prove.F11.G0.Code2
import ConLecheX86Text.F2
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.G0.DropVarsCode

/-- The blocks are the reader's reading of `ib_drop_vars.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version26.fn.ib_drop_vars := by rfl

end ConLecheX86.F2.Prove.F11.G0.DropVarsCode

namespace ConLecheX86.F2.Prove.F11.G0.RecTargetCode

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_rec_target := by rfl

end ConLecheX86.F2.Prove.F11.G0.RecTargetCode
