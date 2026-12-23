import ConLecheX86.Prove.Kept.LmGet
import ConLecheX86Text.F2

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Kept.LmGet

variable [XHost]

omit [XHost] in
set_option maxRecDepth 1000000 in
theorem code_eq_f2 : ConLecheX86.Prove.Kept.LmGet.code = ConLecheX86.Text.F2.fn.lm_get := by rfl

theorem lm_get_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.lm_get k) :
    ConLecheX86.Prove.Kept.LmGet.lmGetC.Meets 0 (Kraken.Labels.label! "lm_get") :=
  ConLecheX86.Prove.Kept.LmGet.lmGet_meets_code (code_eq_f2 ▸ hk)

end ConLecheX86.F2.Prove.Kept.LmGet
