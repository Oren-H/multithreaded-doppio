import ConLecheX86.F2.Prove.Nat.OrRun
import ConLecheX86.F2.Prove.Nat.OrRunText

open Kraken.X64

open X86WP (XHost XInfixAt)
open X86WP.Mech

namespace ConLecheX86.F2.Prove.Nat.Or

variable [XHost]

/-- **`nat_or` meets its contract at the text.** -/
theorem nat_or_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.nat_or k) :
    ConLecheX86.Prove.Nat.Or.natOrC.Meets 0 (Kraken.Labels.label! "nat_or") :=
  OrRun.nat_or_meets_code (OrRun.code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Nat.Or
