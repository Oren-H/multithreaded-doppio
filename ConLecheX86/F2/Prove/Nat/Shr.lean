import ConLecheX86.F2.Prove.Nat.ShrRun
import ConLecheX86.F2.Prove.Nat.ShrRunText

open Kraken.X64

open X86WP (XHost XInfixAt)
open X86WP.Mech

namespace ConLecheX86.F2.Prove.Nat.Shr

variable [XHost]

/-- **`nat_shr` meets its contract at the text.** -/
theorem nat_shr_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.nat_shr k) :
    ConLecheX86.Prove.Nat.natShrC.Meets 0 (Kraken.Labels.label! "nat_shr") :=
  ShrRun.nat_shr_meets_code (ShrRun.code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Nat.Shr
