import ConLecheX86.F2.Prove.F7.InstSpine
import ConLecheX86.F2.Prove.F7.PiResidual
import ConLecheX86.F2.Prove.F5.InstRevPolicy
import ConLecheX86.F2.Prove.F7.PiResidualText
import ConLecheX86.F2.Prove.F7.InstSpineText

open Kraken.X64

namespace ConLecheX86.F2.Prove.F7.IotaB.Mdl

theorem instRevPolicyF2_holds : InstRevPolicyF2 :=
  fun p _ _ _ _ _ _ _ hwf ha => ConLecheX86.F2.Prove.F5.InstRevPolicy.instRevRangeW_policy p hwf.toWF ha

end ConLecheX86.F2.Prove.F7.IotaB.Mdl

namespace ConLecheX86.F2.Prove.F7.IotaB.ISpine

theorem inst_spine_meets_closed (V : ConLecheX86.F2.Prove.F7.KView) [X86WP.XHost] {k : Nat}
    (hk : X86WP.XInfixAt ConLecheX86.Text.F2.fn.inst_spine k) {ndr nd1 nd : Nat} (h1 : ndr ≤ nd)
    (h2 : nd1 + 48 ≤ nd)
    (hir : (ConLecheX86.F2.Prove.F7.instRevRangeK V ndr).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    (hi1 : (ConLecheX86.F2.Prove.F7.inst1K V nd1).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (ConLecheX86.F2.Prove.F7.IotaB.instSpineK V nd).Meets 0 (Kraken.Labels.label! "inst_spine") :=
  inst_spine_meets V Mdl.instRevPolicyF2_holds hk h1 h2 hir hi1

end ConLecheX86.F2.Prove.F7.IotaB.ISpine

namespace ConLecheX86.F2.Prove.F7.IotaB.PiRes

theorem pi_residual_meets_closed (V : ConLecheX86.F2.Prove.F7.KView) [X86WP.XHost] {k : Nat}
    (hk : X86WP.XInfixAt ConLecheX86.Text.F2.fn.pi_residual k) {ndr : Nat}
    (hir : (ConLecheX86.F2.Prove.F7.instRevRangeK V ndr).Meets 0 (Kraken.Labels.label! "inst_rev_range_m")) :
    (ConLecheX86.F2.Prove.F7.IotaB.piResidualK V (ndr + 48)).Meets 0 (Kraken.Labels.label! "pi_residual") :=
  pi_residual_meets V hk Mdl.instRevPolicyF2_holds hir

end ConLecheX86.F2.Prove.F7.IotaB.PiRes
