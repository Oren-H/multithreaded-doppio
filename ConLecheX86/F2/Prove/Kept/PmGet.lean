import ConLecheX86.Prove.Kept.PmGet
import ConLecheX86Text.Version14

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Kept.PmGet

/-- The blocks of `pm_get` are the text of `pm_get.s`. -/
theorem code_eq_text : ConLecheX86.Prove.Kept.PmGet.code = ConLecheX86.Text.Version14.fn.pm_get := by rfl

/-- **`pm_get`, the pinned text**, meets its contract at every placement `k` in any host: with `PairOK p`, the tower flag `e`
and handles `a < 2^32`, `b` (the low half of `rsi`), the call returns with the System V registers kept, nothing written, and
`rax` = `p.get e a b`: 1 more than the value byte of way 0, else way 1, of the set of `key a b` whose key is `key a b` and
whose tower byte is `e`; `0` when neither way matches. -/
theorem pm_get_meets_f2 [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pm_get k) :
    ConLecheX86.Prove.Kept.PmGet.pmGetC.Meets 0 (Kraken.Labels.label! "pm_get") :=
  ConLecheX86.Prove.Kept.PmGet.pmGet_meets_code (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Kept.PmGet
