import ConLecheX86.Carry.Tie
import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.Compose.Placed3.Base
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Compose.Placed3
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Placed3

theorem inf3_pm_put : ConLecheX86.Text.Version26.fn.pm_put <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_pn_dump : ConLecheX86.Text.Version26.fn.pn_dump <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_pn_init : ConLecheX86.Text.F2.fn.pn_init <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.pn_init]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_pn_variant : ConLecheX86.Text.Version26.fn.pn_variant <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_pr_hoist : ConLecheX86.Text.Version26.fn.pr_hoist <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_pr_prepare : ConLecheX86.Text.Version26.fn.pr_prepare <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_prepare_major : ConLecheX86.Text.Version26.fn.prepare_major <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_proof_irrel : ConLecheX86.Text.F2.fn.proof_irrel <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.proof_irrel]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_prop_pw : ConLecheX86.Text.Version26.fn.prop_pw <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ps_nat : ConLecheX86.Text.Version26.fn.ps_nat <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_l (inf_l (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_ps_skip_ws : ConLecheX86.Text.Version26.fn.ps_skip_ws <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_l (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_pv_alls : ConLecheX86.Text.F2.fn.pv_alls <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.pv_alls]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_pv_ctors : ConLecheX86.Text.F2.fn.pv_ctors <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.pv_ctors]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_pv_flags : ConLecheX86.Text.F2.fn.pv_flags <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.pv_flags]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_pv_flat : ConLecheX86.Text.F2.fn.pv_flat <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.pv_flat]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_pv_names_eq : ConLecheX86.Text.F2.fn.pv_names_eq <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.pv_names_eq]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_pv_nparams : ConLecheX86.Text.F2.fn.pv_nparams <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.pv_nparams]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_pv_recs : ConLecheX86.Text.F2.fn.pv_recs <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.pv_recs]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_pv_tele : ConLecheX86.Text.F2.fn.pv_tele <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.pv_tele]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_pv_unsafe : ConLecheX86.Text.F2.fn.pv_unsafe <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.pv_unsafe]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_pwm_put : ConLecheX86.Text.Version26.fn.pwm_put <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_quick_defeq : ConLecheX86.Text.Version26.fn.quick_defeq <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_quot_form_ok : ConLecheX86.Text.F2.fn.quot_form_ok <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.quot_form_ok]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_quot_pin_hit : ConLecheX86.Text.F2.fn.quot_pin_hit <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.quot_pin_hit]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_quot_preds_ok : ConLecheX86.Text.F2.fn.quot_preds_ok <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.quot_preds_ok]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_rec_eta_cert : ConLecheX86.Text.F2.fn.rec_eta_cert <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.rec_eta_cert]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_rec_eta_tele : ConLecheX86.Text.Version26.fn.rec_eta_tele <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_reduce_nat : ConLecheX86.Text.Version26.fn.reduce_nat <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_reduce_pin : ConLecheX86.Text.F2.fn.reduce_pin <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.reduce_pin]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_reduce_proj : ConLecheX86.Text.Version26.fn.reduce_proj <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_res_walk : ConLecheX86.Text.Version26.fn.res_walk <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_rule_body_at : ConLecheX86.Text.F2.fn.rule_body_at <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.rule_body_at]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_rule_get : ConLecheX86.Text.F2.fn.rule_get <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.rule_get]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_rule_put : ConLecheX86.Text.F2.fn.rule_put <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.rule_put]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_spine : ConLecheX86.Text.F2.fn.spine <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.spine]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_st_gen_fix : ConLecheX86.Text.Version26.fn.st_gen_fix <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_st_gen_var : ConLecheX86.Text.Version26.fn.st_gen_var <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_st_intern_str : ConLecheX86.Text.Version26.fn.st_intern_str <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_st_mk_app : ConLecheX86.Text.Version26.fn.st_mk_app <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_st_mk_bignat : ConLecheX86.Text.Version26.fn.st_mk_bignat <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_st_mk_bvar : ConLecheX86.Text.F2.fn.st_mk_bvar <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.st_mk_bvar]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_st_mk_const : ConLecheX86.Text.Version26.fn.st_mk_const <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_st_mk_fvar : ConLecheX86.Text.Version26.fn.st_mk_fvar <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_st_mk_lam : ConLecheX86.Text.Version26.fn.st_mk_lam <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_st_mk_let : ConLecheX86.Text.Version26.fn.st_mk_let <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_st_mk_limax : ConLecheX86.Text.Version26.fn.st_mk_limax <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_st_mk_llist : ConLecheX86.Text.Version26.fn.st_mk_llist <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_st_mk_lmax : ConLecheX86.Text.Version26.fn.st_mk_lmax <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_st_mk_lparam : ConLecheX86.Text.F2.fn.st_mk_lparam <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.st_mk_lparam]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_st_mk_lsucc : ConLecheX86.Text.Version26.fn.st_mk_lsucc <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_st_mk_lzero : ConLecheX86.Text.Version26.fn.st_mk_lzero <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_st_mk_nanon : ConLecheX86.Text.F2.fn.st_mk_nanon <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.st_mk_nanon]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_st_mk_natlit : ConLecheX86.Text.Version26.fn.st_mk_natlit <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_st_mk_nnum : ConLecheX86.Text.F2.fn.st_mk_nnum <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.st_mk_nnum]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_st_mk_nstr : ConLecheX86.Text.Version26.fn.st_mk_nstr <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_st_mk_pi : ConLecheX86.Text.Version26.fn.st_mk_pi <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_st_mk_proj : ConLecheX86.Text.Version26.fn.st_mk_proj <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_st_mk_sort : ConLecheX86.Text.Version26.fn.st_mk_sort <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_st_mk_strlit : ConLecheX86.Text.F2.fn.st_mk_strlit <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.st_mk_strlit]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_str_lit_to_ctor : ConLecheX86.Text.F2.fn.str_lit_to_ctor <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.str_lit_to_ctor]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_struct_eta_cert : ConLecheX86.Text.F2.fn.struct_eta_cert <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.struct_eta_cert]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_struct_eta_expand : ConLecheX86.Text.Version26.fn.struct_eta_expand <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_struct_eta_full : ConLecheX86.Text.F2.fn.struct_eta_full <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.struct_eta_full]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_struct_unit_cert : ConLecheX86.Text.F2.fn.struct_unit_cert <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.struct_unit_cert]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_stuck_irrel : ConLecheX86.Text.Version26.fn.stuck_irrel <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_subst_const0 : ConLecheX86.Text.Version26.fn.subst_const0 <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_subst_const_all : ConLecheX86.Text.F2.fn.subst_const_all <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.subst_const_all]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_unfold_def : ConLecheX86.Text.Version26.fn.unfold_def <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_unit_like_loop : ConLecheX86.Text.Version26.fn.unit_like_loop <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_unres_class : ConLecheX86.Text.Version26.fn.unres_class <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_walk_wrap : ConLecheX86.Text.F2.fn.walk_wrap <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.walk_wrap]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_whnf : ConLecheX86.Text.Version26.fn.whnf <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_whnf_core : ConLecheX86.Text.Version26.fn.whnf_core <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_wscoped : ConLecheX86.Text.Version26.fn.wscoped <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_cap_zero_side : ConLecheX86.Text.Version26.fn.cap_zero_side <:+: ConLecheX86.Text.Version26.code := by
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_lm_get : ConLecheX86.Text.F2.fn.lm_get <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.lm_get]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_lm_put : ConLecheX86.Text.F2.fn.lm_put <:+: ConLecheX86.Text.Version26.code := by
  rw [← ConLecheX86.Carry.Tie.lm_put]
  delta ConLecheX86.Text.Version26.code
  exact inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

end ConLecheX86.F2.Compose.Placed3
