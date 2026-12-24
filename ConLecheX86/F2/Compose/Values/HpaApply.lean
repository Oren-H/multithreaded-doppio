import ConLecheX86.Carry.Tie
import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.Compose.Placed3.Base

open Kraken.X64

namespace ConLecheX86.F2.Compose.Values.HpaApply

open ConLecheX86.Compose.Placed3 (inf_l inf_r)

theorem inf_ps_lines_c16 : ConLecheX86.Text.Version37.fn.ps_lines <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf_fr_parse_c16 : ConLecheX86.Text.Version37.fn.fr_parse <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf_pg_line_c16 : ConLecheX86.Text.Version37.fn.pg_line <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_l (inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

end ConLecheX86.F2.Compose.Values.HpaApply
