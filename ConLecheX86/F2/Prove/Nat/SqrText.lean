import ConLecheX86.F2.Prove.Nat.Sqr
import ConLecheX86.F2.Prove.Nat.SqrCodeText

open Kraken.X64

open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Nat.Sqr

open ConLecheX86.Prove.Nat ConLecheX86.F2.Prove.Nat

variable [XHost]

/-- **`nat_sqr` meets its contract**: the text of `nat_sqr`, placed anywhere in any host program, meets `natSqrC` without a
stack word. -/
theorem nat_sqr_meets_text {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.nat_sqr k) :
    natSqrC.Meets 0 (Kraken.Labels.label! "nat_sqr") :=
  nat_sqr_meets_code (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Nat.Sqr
