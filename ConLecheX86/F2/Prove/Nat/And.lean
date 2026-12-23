import ConLecheX86.Prove.Nat.And
import ConLecheX86Text.F2

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Nat.And

variable [XHost]

omit [XHost] in
set_option maxRecDepth 1000000 in
theorem code_eq_f2 : ConLecheX86.Prove.Nat.And.code = ConLecheX86.Text.F2.fn.nat_and := by rfl

theorem nat_and_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_and k) :
    ConLecheX86.Prove.Nat.And.natAndC.Meets 0 (Kraken.Labels.label! "nat_and") :=
  ConLecheX86.Prove.Nat.And.nat_and_meets_code (code_eq_f2 ▸ hk)

end ConLecheX86.F2.Prove.Nat.And
