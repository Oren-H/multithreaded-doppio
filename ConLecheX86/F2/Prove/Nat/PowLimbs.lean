import ConLecheX86.F2.Prove.Nat.PowDownText

open Kraken.X64

open X86WP (XHost XInfixAt)
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86.Prove.Nat ConLecheX86.F2.Prove.Nat
open ConLecheX86.Pilot (natAddC)

namespace ConLecheX86.F2.Prove.Nat.PowLimbs

variable [XHost]

/-- **`nat_pow_limbs` meets `powC` at the text**, given its three callees at the grant `dg`. -/
theorem nat_pow_limbs_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.nat_pow_limbs k) (dg : Nat)
    (hdg : dg + 64 < 2 ^ 64) (hadd : natAddC.Meets dg (Kraken.Labels.label! "pilot_nat_add"))
    (hsqr : natSqrC.Meets dg (Kraken.Labels.label! "nat_sqr"))
    (hmul : natMulC.Meets dg (Kraken.Labels.label! "nat_mul")) :
    ConLecheX86.Prove.Nat.PowLimbs.powC.Meets (dg + 64) (Kraken.Labels.label! "nat_pow_limbs") :=
  ConLecheX86.F2.Prove.Nat.PowDown.nat_pow_limbs_meets_text hk dg hdg hadd hsqr hmul

end ConLecheX86.F2.Prove.Nat.PowLimbs
