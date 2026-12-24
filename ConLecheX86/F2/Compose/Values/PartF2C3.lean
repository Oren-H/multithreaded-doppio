import ConLecheX86Text.Version26
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2

open Kraken.X64

namespace ConLecheX86.F2.Compose.Values.PartF2C3

set_option maxRecDepth 100000 in
theorem inf3_st_gen_fix_d10 :
    ConLecheX86.Text.Version26.fn.st_gen_fix <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  infix_tree

end ConLecheX86.F2.Compose.Values.PartF2C3
