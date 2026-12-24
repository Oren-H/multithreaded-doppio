import ConLecheX86.F2.Prove.Nat.DivWords.Meets
import ConLecheX86Text.Version37

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Nat.Divmod

variable [XHost]

omit [XHost] in
set_option maxRecDepth 1000000 in
/-- The proved code is the text's `nat_divmod` (kernel-checked by `rfl`). -/
theorem code_eq_text : ConLecheX86.F2.Prove.Nat.DivWords.code = ConLecheX86.Text.Version37.fn.nat_divmod := by rfl

/-- **`nat_divmod` meets its contract over the text.** -/
theorem nat_divmod_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.nat_divmod k) :
    ConLecheX86.Prove.Nat.natDivC.Meets 8 (Kraken.Labels.label! "nat_divmod") :=
  ConLecheX86.F2.Prove.Nat.DivWords.nat_divmod_meets_code (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Nat.Divmod
