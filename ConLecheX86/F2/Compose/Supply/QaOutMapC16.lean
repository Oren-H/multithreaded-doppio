import ConLecheX86.Carry.Tie
import ConLecheX86Text.Version30
import ConLecheX86.Compose.HostOf
import ConLecheX86.Compose.CutTieC3
import ConLecheX86.F2.Tie
import ConLecheX86Text.F9A2
import ConLecheX86Text.F2
import ConLecheX86.Prove.F9.Exh
import ConLecheX86.F2.Prove.F9.PinsB.Forms

open Kraken.X64

namespace ConLecheX86.F2.Compose.Supply.QaOutMapC16

set_option maxRecDepth 100000 in
theorem p_env_find : ConLecheX86.Text.F2.fn.env_find <:+: ConLecheX86.Text.Version30.code := by
  rw [← ConLecheX86.Carry.Tie.env_find]
  delta ConLecheX86.Text.Version30.code
  infix_tree

set_option maxRecDepth 100000 in
theorem p_lps_nodup : ConLecheX86.Text.F9A2.fn.lps_nodup <:+: ConLecheX86.Text.Version30.code := by
  rw [← ConLecheX86.Compose.CutTieC3.F9A2_lps_nodup_c3, ← ConLecheX86.F2.Tie.Checker5_lps_nodup_f2]
  rw [← ConLecheX86.Carry.Tie.lps_nodup]
  delta ConLecheX86.Text.Version30.code
  infix_tree

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

variable {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version30.code ro]

include ro

end ConLecheX86.F2.Compose.Supply.QaOutMapC16
