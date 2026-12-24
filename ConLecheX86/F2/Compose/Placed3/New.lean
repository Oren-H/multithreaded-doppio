import ConLecheX86Text.Version37
import ConLecheX86.Compose.Placed3.Base
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Compose.Placed3
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Placed3

theorem inf3_ctx : ConLecheX86.Text.Version37.fn.ctx <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_l (inf_l (inf_l (inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_former_never_zero : ConLecheX86.Text.Version37.fn.former_never_zero <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_l (inf_l (inf_l (inf_r (inf_l (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_inst_lr : ConLecheX86.Text.Version37.fn.inst_lr <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_kr_far : ConLecheX86.Text.Version37.fn.kr_far <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_proj_field : ConLecheX86.Text.Version37.fn.proj_field <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_proj_mask : ConLecheX86.Text.Version37.fn.proj_mask <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_byte_env : ConLecheX86.Text.Version37.fn.byte_env <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_byte_lit : ConLecheX86.Text.Version37.fn.byte_lit <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_lvl_subst_m : ConLecheX86.Text.Version37.fn.lvl_subst_m <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_moved : ConLecheX86.Text.Version37.fn.moved <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_l (inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_names_consts : ConLecheX86.Text.Version37.fn.names_consts <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_l (inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_names_pass : ConLecheX86.Text.Version37.fn.names_pass <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_l (inf_l (inf_l (inf_l (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_names_first : ConLecheX86.Text.Version37.fn.names_first <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_l (inf_l (inf_l (inf_l (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_nat_sqr : ConLecheX86.Text.Version37.fn.nat_sqr <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_l (inf_l (inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_pm_far : ConLecheX86.Text.Version37.fn.pm_far <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_pm_get_l : ConLecheX86.Text.Version37.fn.pm_get_l <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ps_plain : ConLecheX86.Text.Version37.fn.ps_plain <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_reduce_byte : ConLecheX86.Text.Version37.fn.reduce_byte <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_l (inf_l (inf_l (inf_l (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_str_of_list : ConLecheX86.Text.Version37.fn.str_of_list <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_wm_run : ConLecheX86.Text.Version37.fn.wm_run <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_wm_iota : ConLecheX86.Text.Version37.fn.wm_iota <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_lp_mark : ConLecheX86.Text.Version37.fn.lp_mark <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ps_pick : ConLecheX86.Text.Version37.fn.ps_pick <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ps_hex : ConLecheX86.Text.Version37.fn.ps_hex <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_st_mk_bytelit : ConLecheX86.Text.Version37.fn.st_mk_bytelit <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_sg_cert : ConLecheX86.Text.Version37.fn.sg_cert <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_sg_env : ConLecheX86.Text.Version37.fn.sg_env <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_sg_gates : ConLecheX86.Text.Version37.fn.sg_gates <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_decl_gate : ConLecheX86.Text.Version37.fn.decl_gate <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_dom_match_lv : ConLecheX86.Text.Version37.fn.dom_match_lv <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_inst_lparams_x : ConLecheX86.Text.Version37.fn.inst_lparams_x <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_pa_gap : ConLecheX86.Text.Version37.fn.pa_gap <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_ps_id : ConLecheX86.Text.Version37.fn.ps_id <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_wm_head : ConLecheX86.Text.Version37.fn.wm_head <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_res_mark : ConLecheX86.Text.Version37.fn.res_mark <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_cap_again : ConLecheX86.Text.Version37.fn.cap_again <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_pa_byteval : ConLecheX86.Text.Version37.fn.pa_byteval <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_msk_off : ConLecheX86.Text.Version37.fn.msk_off <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_st_app_far : ConLecheX86.Text.Version37.fn.st_app_far <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_kr_x2 : ConLecheX86.Text.Version37.fn.kr_x2 <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_kr_x_put_w : ConLecheX86.Text.Version37.fn.kr_x_put_w <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_rule_spare : ConLecheX86.Text.Version37.fn.rule_spare <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_asks : ConLecheX86.Text.Version37.fn.asks <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_x2_ends : ConLecheX86.Text.Version37.fn.x2_ends <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_cl_again_more : ConLecheX86.Text.Version37.fn.cl_again_more <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_defeq_two_types : ConLecheX86.Text.Version37.fn.defeq_two_types <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_inst_low : ConLecheX86.Text.Version37.fn.inst_low <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_walk_keep : ConLecheX86.Text.Version37.fn.walk_keep <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_walk_deep : ConLecheX86.Text.Version37.fn.walk_deep <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_inst_rev_q : ConLecheX86.Text.Version37.fn.inst_rev_q <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_close_keep : ConLecheX86.Text.Version37.fn.close_keep <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_walk_was : ConLecheX86.Text.Version37.fn.walk_was <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_block_keep : ConLecheX86.Text.Version37.fn.block_keep <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_walks_b : ConLecheX86.Text.Version37.fn.walks_b <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_lift_keep : ConLecheX86.Text.Version37.fn.lift_keep <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ps_lines_more : ConLecheX86.Text.Version37.fn.ps_lines_more <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_dq_last : ConLecheX86.Text.Version37.fn.dq_last <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_unres_walk : ConLecheX86.Text.Version37.fn.unres_walk <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_walk_back : ConLecheX86.Text.Version37.fn.walk_back <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_walk_back2 : ConLecheX86.Text.Version37.fn.walk_back2 <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  exact inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

end ConLecheX86.F2.Compose.Placed3
