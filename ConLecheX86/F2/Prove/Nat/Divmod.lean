import ConLecheX86.Prove.Nat.Divmod
import ConLecheX86Text.F2

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Nat.Divmod

variable [XHost]

omit [XHost] in
set_option maxRecDepth 1000000 in
theorem code_eq_f2 : ConLecheX86.Prove.Nat.Divmod.code = ConLecheX86.Text.F2.fn.nat_divmod := by rfl

theorem nat_divmod_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_divmod k) :
    ConLecheX86.Prove.Nat.natDivC.Meets 0 (Kraken.Labels.label! "nat_divmod") :=
  ConLecheX86.Prove.Nat.Divmod.nat_divmod_meets_code (code_eq_f2 ▸ hk)

end ConLecheX86.F2.Prove.Nat.Divmod
