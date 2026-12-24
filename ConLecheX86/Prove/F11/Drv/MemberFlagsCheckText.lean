import ConLecheX86.Prove.F11.Drv.MemberFlagsCheck
import ConLecheX86.Prove.F11.Drv.MemberFlagsCheckCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.F11.Drv.MemberFlagsCheck

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.Drv.MemberFlagsCheckCode (code)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
variable [XHost]

/-- **`ib_member_flags_check` meets `mfC` at every placement of the pinned text**. -/
theorem ib_member_flags_check_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F11Drv1.fn.ib_member_flags_check k) :
    mfC.Meets 0 (Kraken.Labels.label! "ib_member_flags_check") :=
  member_flags_meets_code (MemberFlagsCheckCode.code_eq_text ▸ hk)

end ConLecheX86.Prove.F11.Drv.MemberFlagsCheck
