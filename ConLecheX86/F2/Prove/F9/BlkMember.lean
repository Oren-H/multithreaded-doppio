import ConLecheX86.Prove.F9.BlkMember
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86.Prove.F9.BlkMemberText

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F9.BlkMember

variable [XHost]

theorem text_eq : ConLecheX86.Text.F2.fn.pin_list_ok = ConLecheX86.Text.F9A2.fn.pin_list_ok :=
  ConLecheX86.F2.Tie.Checker5_pin_list_ok_f2.trans ConLecheX86.Compose.CutTieC3.F9A2_pin_list_ok_c3

end ConLecheX86.F2.Prove.F9.BlkMember
