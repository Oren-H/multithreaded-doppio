import ConLecheX86.Carry.Tie
import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.Compose.Placed3.Base
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Compose.Placed3
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Placed3

theorem inf3_ib_close_tele : ConLecheX86.Text.F2.fn.ib_close_tele <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_close_tele]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_cons_ctors : ConLecheX86.Text.F2.fn.ib_cons_ctors <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_cons_ctors]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_cons_recs_bare : ConLecheX86.Text.F2.fn.ib_cons_recs_bare <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_cons_recs_bare]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_ib_crec_make : ConLecheX86.Text.F2.fn.ib_crec_make <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_crec_make]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_ctor_groups : ConLecheX86.Text.F2.fn.ib_ctor_groups <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_ctor_groups]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_drop_vars : ConLecheX86.Text.Version14.fn.ib_drop_vars <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_family_key_checks : ConLecheX86.Text.Version14.fn.ib_family_key_checks <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_family_telescope : ConLecheX86.Text.F2.fn.ib_family_telescope <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_family_telescope]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_field_sorts : ConLecheX86.Text.F2.fn.ib_field_sorts <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_field_sorts]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_flags_at : ConLecheX86.Text.F2.fn.ib_flags_at <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_flags_at]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_l (inf_l (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_ib_former_shape : ConLecheX86.Text.F2.fn.ib_former_shape <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_former_shape]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_l (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_fvar_range : ConLecheX86.Text.F2.fn.ib_fvar_range <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_fvar_range]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_gen_rec_check : ConLecheX86.Text.F2.fn.ib_gen_rec_check <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_gen_rec_check]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_ib_inst_pis_with : ConLecheX86.Text.F2.fn.ib_inst_pis_with <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_inst_pis_with]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_install : ConLecheX86.Text.F2.fn.ib_install <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_install]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_iota_parts_at : ConLecheX86.Text.F2.fn.ib_iota_parts_at <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_iota_parts_at]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_iota_parts_of : ConLecheX86.Text.F2.fn.ib_iota_parts_of <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_iota_parts_of]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_iota_parts_rel : ConLecheX86.Text.F2.fn.ib_iota_parts_rel <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_iota_parts_rel]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_ib_iota_rec_of : ConLecheX86.Text.F2.fn.ib_iota_rec_of <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_iota_rec_of]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_is_rec : ConLecheX86.Text.F2.fn.ib_is_rec <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_is_rec]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_large_elim_allowed : ConLecheX86.Text.F2.fn.ib_large_elim_allowed <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_large_elim_allowed]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_l (inf_r (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_ib_lvl_eq : ConLecheX86.Text.F2.fn.ib_lvl_eq <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_lvl_eq]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_l (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_member_counts : ConLecheX86.Text.F2.fn.ib_member_counts <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_member_counts]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_member_flags_check : ConLecheX86.Text.F2.fn.ib_member_flags_check <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_member_flags_check]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_l (inf_r (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_ib_mentions_any : ConLecheX86.Text.F2.fn.ib_mentions_any <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_mentions_any]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_minors_from : ConLecheX86.Text.F2.fn.ib_minors_from <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_minors_from]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_name_nodup : ConLecheX86.Text.F2.fn.ib_name_nodup <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_name_nodup]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_ib_nest_container : ConLecheX86.Text.F2.fn.ib_nest_container <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_nest_container]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_nest_crest : ConLecheX86.Text.F2.fn.ib_nest_crest <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_nest_crest]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_nest_frame_sorts : ConLecheX86.Text.F2.fn.ib_nest_frame_sorts <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_nest_frame_sorts]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_nest_group : ConLecheX86.Text.F2.fn.ib_nest_group <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_nest_group]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_nest_holes : ConLecheX86.Text.F2.fn.ib_nest_holes <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_nest_holes]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_nest_inst_type : ConLecheX86.Text.F2.fn.ib_nest_inst_type <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_nest_inst_type]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_nest_occ : ConLecheX86.Text.F2.fn.ib_nest_occ <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_nest_occ]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_r (inf_l (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_ib_nest_pos : ConLecheX86.Text.F2.fn.ib_nest_pos <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_nest_pos]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_nest_root : ConLecheX86.Text.F2.fn.ib_nest_root <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_nest_root]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_nest_seeds : ConLecheX86.Text.F2.fn.ib_nest_seeds <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_nest_seeds]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_ib_nest_state : ConLecheX86.Text.F2.fn.ib_nest_state <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_nest_state]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_nest_uniform : ConLecheX86.Text.F2.fn.ib_nest_uniform <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_nest_uniform]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_open_pis : ConLecheX86.Text.F2.fn.ib_open_pis <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_open_pis]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_ib_param_levels : ConLecheX86.Text.F2.fn.ib_param_levels <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_param_levels]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_params_ok : ConLecheX86.Text.F2.fn.ib_params_ok <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_params_ok]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_pi_binders : ConLecheX86.Text.F2.fn.ib_pi_binders <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_pi_binders]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_read_block : ConLecheX86.Text.F2.fn.ib_read_block <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_read_block]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_rec_fire : ConLecheX86.Text.F2.fn.ib_rec_fire <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_rec_fire]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_rec_k_expected : ConLecheX86.Text.F2.fn.ib_rec_k_expected <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_rec_k_expected]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_rec_target : ConLecheX86.Text.F2.fn.ib_rec_target <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_rec_target]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_ib_rec_ty_check : ConLecheX86.Text.Version14.fn.ib_rec_ty_check <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_reduce_members : ConLecheX86.Text.Version14.fn.ib_reduce_members <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_replace_apps : ConLecheX86.Text.F2.fn.ib_replace_apps <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_replace_apps]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_ib_replace_fvars : ConLecheX86.Text.F2.fn.ib_replace_fvars <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_replace_fvars]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_rule_binds : ConLecheX86.Text.F2.fn.ib_rule_binds <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_rule_binds]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_rule_out_all : ConLecheX86.Text.F2.fn.ib_rule_out_all <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_rule_out_all]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_ib_rule_reads : ConLecheX86.Text.F2.fn.ib_rule_reads <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_rule_reads]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_stream_closed : ConLecheX86.Text.F2.fn.ib_stream_closed <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_stream_closed]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_stream_k_check : ConLecheX86.Text.F2.fn.ib_stream_k_check <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_stream_k_check]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_stream_nested_ok : ConLecheX86.Text.F2.fn.ib_stream_nested_ok <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_stream_nested_ok]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_stream_recs_check : ConLecheX86.Text.F2.fn.ib_stream_recs_check <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_stream_recs_check]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_stream_rules_check : ConLecheX86.Text.F2.fn.ib_stream_rules_check <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_stream_rules_check]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_stream_rules_shape : ConLecheX86.Text.F2.fn.ib_stream_rules_shape <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_stream_rules_shape]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_l (inf_l (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_ib_strip_pis : ConLecheX86.Text.F2.fn.ib_strip_pis <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_strip_pis]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_l (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_struct_ctor_resid : ConLecheX86.Text.F2.fn.ib_struct_ctor_resid <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_struct_ctor_resid]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_struct_proj_bodies : ConLecheX86.Text.F2.fn.ib_struct_proj_bodies <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_struct_proj_bodies]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_ib_struct_used_later : ConLecheX86.Text.F2.fn.ib_struct_used_later <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_struct_used_later]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_target_abs : ConLecheX86.Text.F2.fn.ib_target_abs <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_target_abs]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_target_class_match : ConLecheX86.Text.F2.fn.ib_target_class_match <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_target_class_match]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_ib_target_k53 : ConLecheX86.Text.F2.fn.ib_target_k53 <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_target_k53]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_target_major_nfs : ConLecheX86.Text.F2.fn.ib_target_major_nfs <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_target_major_nfs]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_target_major_of : ConLecheX86.Text.F2.fn.ib_target_major_of <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_target_major_of]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_target_outside_inst : ConLecheX86.Text.F2.fn.ib_target_outside_inst <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_target_outside_inst]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_target_params_defeq : ConLecheX86.Text.F2.fn.ib_target_params_defeq <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_target_params_defeq]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_target_pi_doms_with : ConLecheX86.Text.F2.fn.ib_target_pi_doms_with <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_target_pi_doms_with]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_target_pins : ConLecheX86.Text.Version14.fn.ib_target_pins <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_ib_walk_fuel : ConLecheX86.Text.F2.fn.ib_walk_fuel <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_walk_fuel]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_whnf_tele : ConLecheX86.Text.Version14.fn.ib_whnf_tele <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_with_sort : ConLecheX86.Text.F2.fn.ib_with_sort <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_with_sort]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_infer : ConLecheX86.Text.Version14.fn.infer <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_inst_lift : ConLecheX86.Text.Version14.fn.inst_lift <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_inst_list : ConLecheX86.Text.F2.fn.inst_list <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.inst_list]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_inst_lparams : ConLecheX86.Text.Version14.fn.inst_lparams <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_inst_rev_m : ConLecheX86.Text.Version14.fn.inst_rev_m <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_inst_spine : ConLecheX86.Text.F2.fn.inst_spine <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.inst_spine]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_iota_case_at : ConLecheX86.Text.F2.fn.iota_case_at <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.iota_case_at]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_iota_certs_full : ConLecheX86.Text.F2.fn.iota_certs_full <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.iota_certs_full]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_iota_index_ok : ConLecheX86.Text.F2.fn.iota_index_ok <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.iota_index_ok]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_iota_rec : ConLecheX86.Text.Version14.fn.iota_rec <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_iota_rec_at : ConLecheX86.Text.F2.fn.iota_rec_at <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.iota_rec_at]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_is_prop_type : ConLecheX86.Text.F2.fn.is_prop_type <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.is_prop_type]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_kr_ctty_get : ConLecheX86.Text.F2.fn.kr_ctty_get <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.kr_ctty_get]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_kr_ctty_put : ConLecheX86.Text.F2.fn.kr_ctty_put <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.kr_ctty_put]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_kr_ctval_get : ConLecheX86.Text.F2.fn.kr_ctval_get <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.kr_ctval_get]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_kr_ctval_put : ConLecheX86.Text.F2.fn.kr_ctval_put <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.kr_ctval_put]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_kr_fresh : ConLecheX86.Text.Version14.fn.kr_fresh <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

end ConLecheX86.F2.Compose.Placed3
