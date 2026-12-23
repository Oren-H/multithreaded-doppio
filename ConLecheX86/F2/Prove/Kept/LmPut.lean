import ConLecheX86.Prove.Kept.LmPut
import ConLecheX86Text.F2

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Kept.LmPut

variable [XHost]

omit [XHost] in
set_option maxRecDepth 1000000 in
theorem code_eq_f2 : ConLecheX86.Prove.Kept.LmPut.lmPutCode = ConLecheX86.Text.F2.fn.lm_put := by rfl

theorem lm_put_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.lm_put k) :
    ConLecheX86.Prove.Kept.LmPut.lmPutC.Meets 0 (Kraken.Labels.label! "lm_put") :=
  ConLecheX86.Prove.Kept.LmPut.lmPut_meets_code (code_eq_f2 ▸ hk)

end ConLecheX86.F2.Prove.Kept.LmPut
