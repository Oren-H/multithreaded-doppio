import ConLecheX86.F2.Prove.Kept.CtGet
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt RdOK WrOK)

namespace ConLecheX86.F2.Prove.Kept

variable [XHost]

omit [XHost] in
theorem ctyCode_eq_text : ctyCode = ConLecheX86.Text.F2.fn.kr_ctty_get := by rfl

omit [XHost] in
theorem cvalCode_eq_text : cvalCode = ConLecheX86.Text.F2.fn.kr_ctval_get := by rfl

theorem kr_ctty_get_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.kr_ctty_get k) :
    (halfGetC false).Meets 0 (Kraken.Labels.label! "kr_ctty_get") :=
  ctyGet_meets_code (ctyCode_eq_text ▸ hk)

theorem kr_ctval_get_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.kr_ctval_get k) :
    (halfGetC true).Meets 0 (Kraken.Labels.label! "kr_ctval_get") :=
  cvalGet_meets_code (cvalCode_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Kept
