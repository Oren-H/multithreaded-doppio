import ConLecheX86Text.Version29
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf

open Kraken.X64

namespace ConLecheX86.Hand.Compose.PlacedLpu2
open ConLecheX86.Compose (inf_l inf_r)

set_option maxRecDepth 100000 in
/-- `lpu2`'s program is a part of the code. -/
theorem inf3_lpu2 : ConLecheX86.Text.Version29.fn.lpu2 <:+: ConLecheX86.Text.Version29.code := by
  delta ConLecheX86.Text.Version29.code
  infix_tree

end ConLecheX86.Hand.Compose.PlacedLpu2
