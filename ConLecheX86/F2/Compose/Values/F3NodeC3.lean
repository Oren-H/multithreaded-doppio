import ConLecheX86.Carry.Tie
import ConLecheX86Text.Version14
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2

open Kraken.X64

namespace ConLecheX86.F2.Compose.Values.F3NodeC3

set_option maxRecDepth 100000 in
theorem inf3_st_mk_natlit_d10 :
    ConLecheX86.Text.Version14.fn.st_mk_natlit <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  infix_tree

set_option maxRecDepth 100000 in
theorem inf3_st_mk_bignat_d10 :
    ConLecheX86.Text.F2.fn.st_mk_bignat <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.st_mk_bignat]
  delta ConLecheX86.Text.Version14.code
  infix_tree

end ConLecheX86.F2.Compose.Values.F3NodeC3
