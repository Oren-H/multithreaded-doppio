import ConLecheX86Text.Version9
import ConLecheX86Text.F2
import ConLecheX86.Compose.Placed3.Base

namespace ConLecheX86.Hand.Compose.Placed3
open ConLecheX86.Compose.Placed3

theorem inf3_st_gen_var_ls : ConLecheX86.Text.Version9.fn.st_gen_var_ls <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

end ConLecheX86.Hand.Compose.Placed3
