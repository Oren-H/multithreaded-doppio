import ConLecheX86.F2.Prove.F9.ArmsCode2
import ConLecheX86Text.Version30

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F9.Arms.Code

open_if_ns ConLecheX86.Prove.F9.Arms.Code ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9 ConLecheX86.Prove

set_option maxRecDepth 100000 in
theorem ccv_eq_text : ccvAll = ConLecheX86.Text.Version30.fn.check_constant_val := by rfl

variable [X86WP.XHost]

theorem ccv_infix {k : Nat} (hk : X86WP.XInfixAt ConLecheX86.Text.Version30.fn.check_constant_val k) :
    X86WP.XInfixAt ccvAll k := by
  rw [← ccv_eq_text] at hk; exact hk

end ConLecheX86.F2.Prove.F9.Arms.Code
