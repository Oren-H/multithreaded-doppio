import ConLecheX86.Prove.Kept.LeqvPut
import ConLecheX86Text.F2

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Kept.LeqvPut

variable [XHost]

omit [XHost] in
set_option maxRecDepth 1000000 in
theorem code_eq_f2 : ConLecheX86.Prove.Kept.leqvPutCode = ConLecheX86.Text.F2.fn.leqv_put := by rfl

theorem leqv_put_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.leqv_put k) :
    ConLecheX86.Prove.Kept.leqvPutC.Meets 0 (Kraken.Labels.label! "leqv_put") :=
  ConLecheX86.Prove.Kept.leqvPut_meets_code (code_eq_f2 ▸ hk)

end ConLecheX86.F2.Prove.Kept.LeqvPut
