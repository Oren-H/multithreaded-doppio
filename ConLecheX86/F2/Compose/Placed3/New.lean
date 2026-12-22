import ConLecheX86Text.Version9
import ConLecheX86.Compose.Placed3.Base
import ConLecheX86.F2.Gen.OpenIf

namespace ConLecheX86.F2.Compose.Placed3
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Placed3

theorem inf3_former_never_zero : ConLecheX86.Text.Version9.fn.former_never_zero <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_l (inf_l (inf_l (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_byte_env : ConLecheX86.Text.Version9.fn.byte_env <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_l (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_byte_lit : ConLecheX86.Text.Version9.fn.byte_lit <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_lvl_subst_m : ConLecheX86.Text.Version9.fn.lvl_subst_m <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_pg_apply : ConLecheX86.Text.Version9.fn.pg_apply <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_rn_front : ConLecheX86.Text.Version9.fn.rn_front <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_rn_parse : ConLecheX86.Text.Version9.fn.rn_parse <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_rn_line : ConLecheX86.Text.Version9.fn.rn_line <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_rn_ids : ConLecheX86.Text.Version9.fn.rn_ids <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_rn_ind : ConLecheX86.Text.Version9.fn.rn_ind <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_pm_get_l : ConLecheX86.Text.Version9.fn.pm_get_l <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_reduce_byte : ConLecheX86.Text.Version9.fn.reduce_byte <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_str_of_list : ConLecheX86.Text.Version9.fn.str_of_list <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_pa_byteval : ConLecheX86.Text.Version9.fn.pa_byteval <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ps_hex : ConLecheX86.Text.Version9.fn.ps_hex <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_st_mk_bytelit : ConLecheX86.Text.Version9.fn.st_mk_bytelit <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_sg_cert : ConLecheX86.Text.Version9.fn.sg_cert <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_sg_env : ConLecheX86.Text.Version9.fn.sg_env <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_sg_gates : ConLecheX86.Text.Version9.fn.sg_gates <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_decl_gate : ConLecheX86.Text.Version9.fn.decl_gate <:+: ConLecheX86.Text.Version9.code := by
  delta ConLecheX86.Text.Version9.code
  exact inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

end ConLecheX86.F2.Compose.Placed3
