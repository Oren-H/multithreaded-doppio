import ConLecheX86.Prove.Nat.GcdLimbs
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.Prove.Nat.GcdLimbsText

open Kraken.X64

open X86WP (XHost XInfixAt)
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86 ConLecheX86.Prove.Nat ConLecheX86.Pilot ConLecheX86.Prove.Nat.GcdLimbs

namespace ConLecheX86.F2.Prove.Nat.GcdLimbs

variable [XHost]

omit [XHost] in
theorem text_eq_f2 : ConLecheX86.Text.F2.fn.nat_gcd_limbs = ConLecheX86.Text.Node1.fn.nat_gcd_limbs :=
  (ConLecheX86.F2.Tie.Checker5_nat_gcd_limbs_f2.trans ConLecheX86.Compose.CutTieC3.Node1_nat_gcd_limbs_c3)

theorem nat_gcd_limbs_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_gcd_limbs k) (dg : Nat)
    (hdg : dg + 64 < 2 ^ 64) (hadd : natAddC.Meets dg (Kraken.Labels.label! "pilot_nat_add"))
    (hdiv : natDivC.Meets dg (Kraken.Labels.label! "nat_divmod")) :
    gcdC.Meets (dg + 64) (Kraken.Labels.label! "nat_gcd_limbs") :=
  ConLecheX86.Prove.Nat.GcdLimbs.nat_gcd_limbs_meets (text_eq_f2 ▸ hk) dg hdg hadd hdiv

end ConLecheX86.F2.Prove.Nat.GcdLimbs
