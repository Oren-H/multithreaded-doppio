import ConLecheX86.Carry.Tie
import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.Compose.Placed3.Base
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Compose.Placed3C16
open_if_ns ConLecheX86.Compose

open ConLecheX86.Compose.Placed3

theorem inf3_ib_crec_make : ConLecheX86.Text.F2.fn.ib_crec_make <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_crec_make]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_install_prefix : ConLecheX86.Text.F2.fn.ib_install_prefix <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_install_prefix]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_ib_param_levels : ConLecheX86.Text.F2.fn.ib_param_levels <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_param_levels]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_kr_fresh : ConLecheX86.Text.Version14.fn.kr_fresh <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

end ConLecheX86.F2.Compose.Placed3C16
