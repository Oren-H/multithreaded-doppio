import ConLecheX86.Prove.F11.Drv.MemberFlagsCheck
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.Prove.F11.Drv.MemberFlagsCheckText

open Kraken.X64

open X86WP

namespace ConLecheX86.F2.Prove.F11.Drv.MemberFlagsCheck

variable [XHost]

theorem ib_member_flags_check_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_member_flags_check k) :
    ConLecheX86.Prove.F11.Drv.MemberFlagsCheck.mfC.Meets 0
      (Kraken.Labels.label! "ib_member_flags_check") :=
  ConLecheX86.Prove.F11.Drv.MemberFlagsCheck.ib_member_flags_check_meets
    (by rw [← ConLecheX86.Compose.CutTieC3.F11Drv1_ib_member_flags_check_c3,
        ← ConLecheX86.F2.Tie.Checker5_ib_member_flags_check_f2]; exact hk)

end ConLecheX86.F2.Prove.F11.Drv.MemberFlagsCheck
