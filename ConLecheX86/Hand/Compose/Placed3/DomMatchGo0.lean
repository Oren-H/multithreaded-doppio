import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.Compose.Placed3.Base

open Kraken.X64

namespace ConLecheX86.Hand.Compose.Placed3
open ConLecheX86.Compose.Placed3

theorem inf3_dom_match_go0 : ConLecheX86.Text.Version37.fn.dom_match_go0 <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

end ConLecheX86.Hand.Compose.Placed3
