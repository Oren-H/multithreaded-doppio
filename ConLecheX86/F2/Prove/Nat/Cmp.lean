import ConLecheX86.Prove.Nat.Cmp
import ConLecheX86Text.F2

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Nat.Cmp

variable [XHost]

omit [XHost] in
set_option maxRecDepth 1000000 in
theorem code_eq_f2 : ConLecheX86.Prove.Nat.Cmp.code = ConLecheX86.Text.F2.fn.nat_cmp := by rfl

theorem nat_cmp_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_cmp k) :
    ConLecheX86.Prove.Nat.Cmp.natCmpC.Meets 0 (Kraken.Labels.label! "nat_cmp") :=
  ConLecheX86.Prove.Nat.Cmp.natCmp_meets_code (code_eq_f2 ▸ hk)

end ConLecheX86.F2.Prove.Nat.Cmp
