import ConLecheX86.F2.Prove.Nat.AndRun
import ConLecheX86.F2.Prove.Nat.AndRunText

open Kraken.X64

open X86WP (XHost XInfixAt)
open X86WP.Mech

namespace ConLecheX86.F2.Prove.Nat.And

variable [XHost]

/-- **`nat_and` meets its contract at the text.** -/
theorem nat_and_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.nat_and k) :
    ConLecheX86.Prove.Nat.And.natAndC.Meets 0 (Kraken.Labels.label! "nat_and") :=
  AndRun.nat_and_meets_code (AndRun.code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Nat.And
