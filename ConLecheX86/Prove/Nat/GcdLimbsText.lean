import ConLecheX86.Prove.Nat.GcdLimbs
import ConLecheX86.Prove.Nat.GcdLimbsCodeText

open Kraken.X64

open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Nat.GcdLimbs

open ConLecheX86 ConLecheX86.Prove.Nat ConLecheX86.Pilot
variable [XHost]

/-- **`nat_gcd_limbs` (the reader's reading of its pinned text) meets `gcdC`**: for canonical `a`, `b` (lent
read-only) and a limb space `L` of `C < 2^53` words (owned), it either gives up by `cl_exhausted` before any write
(`4 (max(|a|,|b|) + 1) > C`), or returns with `rax`, `rdx` naming a canonical slice of the new limb space whose value
is `gcd(a, b)`, the System V registers kept, nothing outside `L` written. -/
theorem nat_gcd_limbs_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Node1.fn.nat_gcd_limbs k) (dg : Nat)
    (hdg : dg + 64 < 2 ^ 64) (hadd : natAddC.Meets dg (Kraken.Labels.label! "pilot_nat_add"))
    (hdiv : natDivC.Meets dg (Kraken.Labels.label! "nat_divmod")) :
    gcdC.Meets (dg + 64) (Kraken.Labels.label! "nat_gcd_limbs") :=
  gcd_meets_code (code_eq_text ▸ hk) dg hdg hadd hdiv

end ConLecheX86.Prove.Nat.GcdLimbs
