import ConLecheX86.Prove.Kept.LeqvGet
import ConLecheX86Text.F2

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Kept.LeqvGet

variable [XHost]

omit [XHost] in
set_option maxRecDepth 1000000 in
theorem code_eq_f2 : ConLecheX86.Prove.Kept.leqvGetCode = ConLecheX86.Text.F2.fn.leqv_get := by rfl

theorem leqv_get_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.leqv_get k) :
    ConLecheX86.Prove.Kept.leqvGetC.Meets 0 (Kraken.Labels.label! "leqv_get") :=
  ConLecheX86.Prove.Kept.leqvGet_meets_code (code_eq_f2 ▸ hk)

end ConLecheX86.F2.Prove.Kept.LeqvGet
