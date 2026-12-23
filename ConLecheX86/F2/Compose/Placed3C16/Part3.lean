import ConLecheX86.F2.Compose.Placed3.LeqText
import ConLecheX86.Carry.Tie
import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.Compose.Placed3.Base
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Compose.Placed3C16
open_if_ns ConLecheX86.Compose

open ConLecheX86.Compose.Placed3

theorem inf3_kr_x_get : ConLecheX86.Text.F2.fn.kr_x_get <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.kr_x_get]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_kr_x_put : ConLecheX86.Text.Version14.fn.kr_x_put <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_lit_shape_ok : ConLecheX86.Text.Version14.fn.lit_shape_ok <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_l (inf_l (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_lps_eq : ConLecheX86.Text.F2.fn.lps_eq <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.lps_eq]
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_l (inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_nat_op_guard : ConLecheX86.Text.F2.fn.nat_op_guard <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.nat_op_guard]
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_l (inf_l (inf_r (inf_l (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_nat_shape : ConLecheX86.Text.F2.fn.nat_shape <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.nat_shape]
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_of_reduce_ax_ok : ConLecheX86.Text.F2.fn.of_reduce_ax_ok <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.of_reduce_ax_ok]
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_ovl_pop_to : ConLecheX86.Text.F2.fn.ovl_pop_to <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ovl_pop_to]
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_pin_cv_ok : ConLecheX86.Text.F2.fn.pin_cv_ok <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.pin_cv_ok]
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_pin_eq : ConLecheX86.Text.F2.fn.pin_eq <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.pin_eq]
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_pin_term_guard : ConLecheX86.Text.F2.fn.pin_term_guard <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.pin_term_guard]
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (inf_l (List.infix_refl _))))))))

end ConLecheX86.F2.Compose.Placed3C16
