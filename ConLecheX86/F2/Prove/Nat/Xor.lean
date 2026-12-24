import ConLecheX86.F2.Prove.Nat.XorRun
import ConLecheX86.F2.Prove.Nat.XorRunText

open Kraken.X64

open X86WP (XHost XInfixAt)
open X86WP.Mech

namespace ConLecheX86.F2.Prove.Nat.Xor

variable [XHost]

/-- **`nat_xor` meets its contract at the text.** -/
theorem nat_xor_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.nat_xor k) :
    ConLecheX86.Prove.Nat.Xor.natXorC.Meets 0 (Kraken.Labels.label! "nat_xor") :=
  XorRun.nat_xor_meets_code (XorRun.code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Nat.Xor
