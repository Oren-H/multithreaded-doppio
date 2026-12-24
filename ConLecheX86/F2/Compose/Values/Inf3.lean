import ConLecheX86.Carry.Tie
import ConLecheX86Text.Version30
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2

open Kraken.X64

namespace ConLecheX86.F2.Compose.Values.Inf3

set_option maxRecDepth 100000 in
theorem inf3_st_mk_app_ir3 :
    ConLecheX86.Text.Version30.fn.st_mk_app <:+: ConLecheX86.Text.Version30.code := by
  delta ConLecheX86.Text.Version30.code
  infix_tree

end ConLecheX86.F2.Compose.Values.Inf3
