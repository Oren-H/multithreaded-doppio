import ConLecheX86.F2.Prove.Nat.PowDown
import ConLecheX86.F2.Prove.Nat.PowDownCodeText

open Kraken.X64

open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Nat.PowDown

open ConLecheX86.Prove.Nat ConLecheX86.F2.Prove.Nat
open ConLecheX86.Pilot (natAddC)
open ConLecheX86.Prove.Nat.PowLimbs (powC)

variable [XHost]

/-- **`nat_pow_limbs` meets its contract**: the text of `nat_pow_limbs`, placed anywhere in any host program, meets `powC` with
the grant `dg + 64`, given its three callees at the grant `dg`. -/
theorem nat_pow_limbs_meets_text {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.nat_pow_limbs k) (dg : Nat)
    (hdg : dg + 64 < 2 ^ 64) (hadd : natAddC.Meets dg (Kraken.Labels.label! "pilot_nat_add"))
    (hsqr : natSqrC.Meets dg (Kraken.Labels.label! "nat_sqr")) (hmul : natMulC.Meets dg (Kraken.Labels.label! "nat_mul")) :
    powC.Meets (dg + 64) (Kraken.Labels.label! "nat_pow_limbs") :=
  nat_pow_limbs_meets_code (code_eq_text ▸ hk) dg hdg hadd hsqr hmul

end ConLecheX86.F2.Prove.Nat.PowDown
