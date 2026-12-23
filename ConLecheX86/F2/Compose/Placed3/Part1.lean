import ConLecheX86.Carry.Tie
import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.Compose.Placed3.Base
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Compose.Placed3
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Placed3

theorem inf3_abs_range : ConLecheX86.Text.Version14.fn.abs_range <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_l (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_all_lparams_defined : ConLecheX86.Text.Version14.fn.all_lparams_defined <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_bi_init : ConLecheX86.Text.Version14.fn.bi_init <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_check_constant_val : ConLecheX86.Text.F2.fn.check_constant_val <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.check_constant_val]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_const_ty_at : ConLecheX86.Text.Version14.fn.const_ty_at <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_const_val_at : ConLecheX86.Text.Version14.fn.const_val_at <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_consts_resolve : ConLecheX86.Text.Version14.fn.consts_resolve <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_defeq : ConLecheX86.Text.Version14.fn.defeq <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_l (inf_r (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_defeq_binders : ConLecheX86.Text.Version14.fn.defeq_binders <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_defeq_list : ConLecheX86.Text.Version14.fn.defeq_list <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_defeq_offset : ConLecheX86.Text.Version14.fn.defeq_offset <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_defeq_proj_pair : ConLecheX86.Text.Version14.fn.defeq_proj_pair <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_defeq_spine : ConLecheX86.Text.Version14.fn.defeq_spine <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_defeq_stuck : ConLecheX86.Text.Version14.fn.defeq_stuck <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_dm_tp_check : ConLecheX86.Text.F2.fn.dm_tp_check <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.dm_tp_check]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_r (inf_l (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_dm_tp_guard : ConLecheX86.Text.F2.fn.dm_tp_guard <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.dm_tp_guard]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ensure_sort : ConLecheX86.Text.F2.fn.ensure_sort <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ensure_sort]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_env_find : ConLecheX86.Text.F2.fn.env_find <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.env_find]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_env_find_proj : ConLecheX86.Text.F2.fn.env_find_proj <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.env_find_proj]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_env_find_table : ConLecheX86.Text.F2.fn.env_find_table <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.env_find_table]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_env_install_axiom : ConLecheX86.Text.F2.fn.env_install_axiom <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.env_install_axiom]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_env_install_cv : ConLecheX86.Text.F2.fn.env_install_cv <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.env_install_cv]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_env_install_defn : ConLecheX86.Text.F2.fn.env_install_defn <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.env_install_defn]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_env_install_opaque : ConLecheX86.Text.F2.fn.env_install_opaque <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.env_install_opaque]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_env_install_quot : ConLecheX86.Text.F2.fn.env_install_quot <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.env_install_quot]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_env_install_thm : ConLecheX86.Text.F2.fn.env_install_thm <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.env_install_thm]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_env_lit_res : ConLecheX86.Text.Version14.fn.env_lit_res <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_eta_cert : ConLecheX86.Text.F2.fn.eta_cert <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.eta_cert]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_former_sort_loop : ConLecheX86.Text.F2.fn.former_sort_loop <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.former_sort_loop]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_fr_main : ConLecheX86.Text.Version14.fn.fr_main <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_fr_reset_ids : ConLecheX86.Text.F2.fn.fr_reset_ids <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.fr_reset_ids]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_has_loose_bvar : ConLecheX86.Text.F2.fn.has_loose_bvar <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.has_loose_bvar]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_abs_ctor_sorts : ConLecheX86.Text.F2.fn.ib_abs_ctor_sorts <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_abs_ctor_sorts]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_alloc : ConLecheX86.Text.F2.fn.ib_alloc <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_alloc]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_ann_eq : ConLecheX86.Text.F2.fn.ib_ann_eq <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_ann_eq]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_l (inf_l (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_ib_ann_ident : ConLecheX86.Text.F2.fn.ib_ann_ident <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_ann_ident]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_l (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_aux_rule_fire : ConLecheX86.Text.F2.fn.ib_aux_rule_fire <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_aux_rule_fire]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_block_flags_check : ConLecheX86.Text.F2.fn.ib_block_flags_check <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_block_flags_check]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_ib_block_nest_ctx : ConLecheX86.Text.F2.fn.ib_block_nest_ctx <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_block_nest_ctx]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_block_reads : ConLecheX86.Text.F2.fn.ib_block_reads <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_block_reads]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_block_tables : ConLecheX86.Text.F2.fn.ib_block_tables <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_block_tables]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_l (inf_l (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_ib_caps_at : ConLecheX86.Text.F2.fn.ib_caps_at <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_caps_at]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_l (inf_l (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_check_agree : ConLecheX86.Text.F2.fn.ib_check_agree <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_check_agree]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_check_block : ConLecheX86.Text.F2.fn.ib_check_block <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_check_block]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_check_block_classes : ConLecheX86.Text.F2.fn.ib_check_block_classes <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_check_block_classes]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_check_block_pass : ConLecheX86.Text.F2.fn.ib_check_block_pass <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_check_block_pass]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_check_block_tail : ConLecheX86.Text.F2.fn.ib_check_block_tail <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_check_block_tail]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_check_bound : ConLecheX86.Text.F2.fn.ib_check_bound <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_check_bound]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_l (inf_r (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_ib_check_ctors : ConLecheX86.Text.F2.fn.ib_check_ctors <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_check_ctors]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_l (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_check_idx_sorts : ConLecheX86.Text.F2.fn.ib_check_idx_sorts <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_check_idx_sorts]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_l (inf_r (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_check_ind_decl : ConLecheX86.Text.F2.fn.ib_check_ind_decl <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_check_ind_decl]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_ib_check_inds : ConLecheX86.Text.F2.fn.ib_check_inds <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_check_inds]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_check_positivity : ConLecheX86.Text.F2.fn.ib_check_positivity <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_check_positivity]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_check_struct_doms : ConLecheX86.Text.F2.fn.ib_check_struct_doms <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_check_struct_doms]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_ib_check_sum_ctor : ConLecheX86.Text.F2.fn.ib_check_sum_ctor <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_check_sum_ctor]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_check_tables : ConLecheX86.Text.F2.fn.ib_check_tables <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_check_tables]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_check_tele : ConLecheX86.Text.F2.fn.ib_check_tele <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_check_tele]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_class_fe_r : ConLecheX86.Text.F2.fn.ib_class_fe_r <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_class_fe_r]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_class_fields_agree : ConLecheX86.Text.F2.fn.ib_class_fields_agree <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_class_fields_agree]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_class_fields_of : ConLecheX86.Text.F2.fn.ib_class_fields_of <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_class_fields_of]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_class_former_ty : ConLecheX86.Text.F2.fn.ib_class_former_ty <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_class_former_ty]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_r (inf_l (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_ib_class_gen_pieces : ConLecheX86.Text.F2.fn.ib_class_gen_pieces <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_class_gen_pieces]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_r (inf_l (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_class_gen_rec_ty : ConLecheX86.Text.F2.fn.ib_class_gen_rec_ty <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_class_gen_rec_ty]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_r (inf_l (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_class_gen_rule : ConLecheX86.Text.F2.fn.ib_class_gen_rule <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_class_gen_rule]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _))))))))

theorem inf3_ib_class_majors : ConLecheX86.Text.F2.fn.ib_class_majors <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_class_majors]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_class_minor_slot : ConLecheX86.Text.F2.fn.ib_class_minor_slot <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_class_minor_slot]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_class_minor_ty : ConLecheX86.Text.F2.fn.ib_class_minor_ty <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_class_minor_ty]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_ib_class_prefix_binders : ConLecheX86.Text.F2.fn.ib_class_prefix_binders <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_class_prefix_binders]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_class_read : ConLecheX86.Text.F2.fn.ib_class_read <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_class_read]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_class_read_minor : ConLecheX86.Text.F2.fn.ib_class_read_minor <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_class_read_minor]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_class_read_slots : ConLecheX86.Text.Version14.fn.ib_class_read_slots <:+: ConLecheX86.Text.Version14.code := by
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_l (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_class_rec_tys_ok : ConLecheX86.Text.F2.fn.ib_class_rec_tys_ok <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_class_rec_tys_ok]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_class_rules_ok : ConLecheX86.Text.F2.fn.ib_class_rules_ok <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_class_rules_ok]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_r (inf_l (inf_r (inf_r (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_class_seeds : ConLecheX86.Text.F2.fn.ib_class_seeds <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_class_seeds]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (inf_l (List.infix_refl _))))))))

theorem inf3_ib_class_stream_recs : ConLecheX86.Text.F2.fn.ib_class_stream_recs <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_class_stream_recs]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_l (List.infix_refl _)))))))))

theorem inf3_ib_classes_ctors : ConLecheX86.Text.F2.fn.ib_classes_ctors <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_classes_ctors]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (inf_l (inf_r (inf_r (List.infix_refl _)))))))))

theorem inf3_ib_classes_nfs : ConLecheX86.Text.F2.fn.ib_classes_nfs <:+: ConLecheX86.Text.Version14.code := by
  rw [← ConLecheX86.Carry.Tie.ib_classes_nfs]
  delta ConLecheX86.Text.Version14.code
  exact inf_l (inf_l (inf_r (inf_r (inf_r (inf_l (inf_r (inf_l (List.infix_refl _))))))))

end ConLecheX86.F2.Compose.Placed3
