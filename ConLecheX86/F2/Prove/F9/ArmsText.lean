import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F9.ArmsCode2

open Kraken.X64

namespace ConLecheX86.F2.Prove.F9.Arms.Code

set_option maxRecDepth 100000 in
theorem declArms_eq_text : declArms = ConLecheX86.Text.Version14.fn.decl_arms := by rfl

end ConLecheX86.F2.Prove.F9.Arms.Code
