import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.CutTieC3
import ConLecheX86.F2.Compose.CutTieC3C2
import ConLecheX86.Check.Final
import ConLecheX86Text.Checker5
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Compose.Placed3
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Placed3

theorem inf3t_F11Abs1_ib_abs_ctor_sorts : ConLecheX86.Text.F2.fn.ib_abs_ctor_sorts <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Abs1_ib_abs_ctor_sorts_c3]; exact inf3_ib_abs_ctor_sorts

theorem inf3t_F11Blk1_ib_ctor_groups : ConLecheX86.Text.F2.fn.ib_ctor_groups <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Blk1_ib_ctor_groups_c3]; exact inf3_ib_ctor_groups

theorem inf3t_F11Blk1_ib_member_counts : ConLecheX86.Text.F2.fn.ib_member_counts <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Blk1_ib_member_counts_c3]; exact inf3_ib_member_counts

theorem inf3t_F11Blk1_ib_read_block : ConLecheX86.Text.F2.fn.ib_read_block <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Blk1_ib_read_block_c3]; exact inf3_ib_read_block

theorem inf3t_F11Blk1_ib_with_sort : ConLecheX86.Text.F2.fn.ib_with_sort <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Blk1_ib_with_sort_c3]; exact inf3_ib_with_sort

theorem inf3t_F11Class1_ib_gen_rec_check : ConLecheX86.Text.F2.fn.ib_gen_rec_check <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Class1_ib_gen_rec_check_c3]; exact inf3_ib_gen_rec_check

theorem inf3t_F11Class1_ib_target_abs : ConLecheX86.Text.Version37.fn.ib_target_abs <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Class1_ib_target_abs_c3]; exact inf3_ib_target_abs

theorem inf3t_F11Class1_ib_target_class_match : ConLecheX86.Text.F2.fn.ib_target_class_match <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Class1_ib_target_class_match_c3]; exact inf3_ib_target_class_match

theorem inf3t_F11Class1_ib_target_pins : ConLecheX86.Text.Version37.fn.ib_target_pins <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Class1_ib_target_pins_c3]; exact inf3_ib_target_pins

theorem inf3t_F11Crec1_ib_crec_make : ConLecheX86.Text.F2.fn.ib_crec_make <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Crec1_ib_crec_make_c3]; exact inf3_ib_crec_make

theorem inf3t_F11Crest1_ib_inst_pis_with : ConLecheX86.Text.F2.fn.ib_inst_pis_with <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Crest1_ib_inst_pis_with_c3]; exact inf3_ib_inst_pis_with

theorem inf3t_F11Drv1_ib_check_block : ConLecheX86.Text.F2.fn.ib_check_block <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Drv1_ib_check_block_c3]; exact inf3_ib_check_block

theorem inf3t_F11Drv1_ib_check_block_pass : ConLecheX86.Text.F2.fn.ib_check_block_pass <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Drv1_ib_check_block_pass_c3]; exact inf3_ib_check_block_pass

theorem inf3t_F11Drv1_ib_check_block_tail : ConLecheX86.Text.F2.fn.ib_check_block_tail <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Drv1_ib_check_block_tail_c3]; exact inf3_ib_check_block_tail

theorem inf3t_F11Drv1_ib_check_inds : ConLecheX86.Text.F2.fn.ib_check_inds <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Drv1_ib_check_inds_c3]; exact inf3_ib_check_inds

theorem inf3t_F11Fam1_ib_family_key_checks : ConLecheX86.Text.Version37.fn.ib_family_key_checks <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Fam1_ib_family_key_checks_c3]; exact inf3_ib_family_key_checks

theorem inf3t_F11Fam1_ib_family_telescope : ConLecheX86.Text.F2.fn.ib_family_telescope <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Fam1_ib_family_telescope_c3]; exact inf3_ib_family_telescope

theorem inf3t_F11G0_1_ib_alloc : ConLecheX86.Text.F2.fn.ib_alloc <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11G0_1_ib_alloc_c3]; exact inf3_ib_alloc

theorem inf3t_F11G0_1_ib_fvar_range : ConLecheX86.Text.Version37.fn.ib_fvar_range <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11G0_1_ib_fvar_range_c3]; exact inf3_ib_fvar_range

theorem inf3t_F11G0_1_ib_name_nodup : ConLecheX86.Text.F2.fn.ib_name_nodup <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11G0_1_ib_name_nodup_c3]; exact inf3_ib_name_nodup

theorem inf3t_F11G0_1_ib_open_pis : ConLecheX86.Text.F2.fn.ib_open_pis <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11G0_1_ib_open_pis_c3]; exact inf3_ib_open_pis

theorem inf3t_F11G0_1_ib_pi_binders : ConLecheX86.Text.F2.fn.ib_pi_binders <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11G0_1_ib_pi_binders_c3]; exact inf3_ib_pi_binders

theorem inf3t_F11G0_1_ib_strip_pis : ConLecheX86.Text.F2.fn.ib_strip_pis <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11G0_1_ib_strip_pis_c3]; exact inf3_ib_strip_pis

theorem inf3t_F11G0_2_ib_drop_vars : ConLecheX86.Text.Version37.fn.ib_drop_vars <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11G0_2_ib_drop_vars_c3]; exact inf3_ib_drop_vars

theorem inf3t_F11G0_2_ib_rec_target : ConLecheX86.Text.F2.fn.ib_rec_target <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11G0_2_ib_rec_target_c3]; exact inf3_ib_rec_target

theorem inf3t_F11G2_1_ib_caps_at : ConLecheX86.Text.F2.fn.ib_caps_at <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11G2_1_ib_caps_at_c3]; exact inf3_ib_caps_at

theorem inf3t_F11G2_1_ib_check_agree : ConLecheX86.Text.F2.fn.ib_check_agree <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11G2_1_ib_check_agree_c3]; exact inf3_ib_check_agree

theorem inf3t_F11G2_1_ib_check_bound : ConLecheX86.Text.F2.fn.ib_check_bound <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11G2_1_ib_check_bound_c3]; exact inf3_ib_check_bound

theorem inf3t_F11G2_1_ib_check_ctors : ConLecheX86.Text.F2.fn.ib_check_ctors <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11G2_1_ib_check_ctors_c3]; exact inf3_ib_check_ctors

theorem inf3t_F11G2_1_ib_check_idx_sorts : ConLecheX86.Text.F2.fn.ib_check_idx_sorts <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11G2_1_ib_check_idx_sorts_c3]; exact inf3_ib_check_idx_sorts

theorem inf3t_F11G2_1_ib_check_sum_ctor : ConLecheX86.Text.F2.fn.ib_check_sum_ctor <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11G2_1_ib_check_sum_ctor_c3]; exact inf3_ib_check_sum_ctor

theorem inf3t_F11G2_1_ib_check_tele : ConLecheX86.Text.F2.fn.ib_check_tele <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11G2_1_ib_check_tele_c3]; exact inf3_ib_check_tele

theorem inf3t_F11G2_1_ib_flags_at : ConLecheX86.Text.F2.fn.ib_flags_at <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11G2_1_ib_flags_at_c3]; exact inf3_ib_flags_at

theorem inf3t_F11G4T1_ib_class_fields_agree : ConLecheX86.Text.F2.fn.ib_class_fields_agree <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11G4T1_ib_class_fields_agree_c3]; exact inf3_ib_class_fields_agree

theorem inf3t_F11G4T1_ib_class_former_ty : ConLecheX86.Text.F2.fn.ib_class_former_ty <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11G4T1_ib_class_former_ty_c3]; exact inf3_ib_class_former_ty

theorem inf3t_F11G4T1_ib_class_minor_slot : ConLecheX86.Text.F2.fn.ib_class_minor_slot <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11G4T1_ib_class_minor_slot_c3]; exact inf3_ib_class_minor_slot

theorem inf3t_F11G4T1_ib_classes_ctors : ConLecheX86.Text.F2.fn.ib_classes_ctors <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11G4T1_ib_classes_ctors_c3]; exact inf3_ib_classes_ctors

theorem inf3t_F11G4T1_ib_target_k53 : ConLecheX86.Text.F2.fn.ib_target_k53 <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11G4T1_ib_target_k53_c3]; exact inf3_ib_target_k53

theorem inf3t_F11G4T1_ib_target_major_of : ConLecheX86.Text.F2.fn.ib_target_major_of <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11G4T1_ib_target_major_of_c3]; exact inf3_ib_target_major_of

theorem inf3t_F11G4_1_ib_aux_rule_fire : ConLecheX86.Text.F2.fn.ib_aux_rule_fire <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11G4_1_ib_aux_rule_fire_c3]; exact inf3_ib_aux_rule_fire

theorem inf3t_F11G4_1_ib_large_elim_allowed : ConLecheX86.Text.F2.fn.ib_large_elim_allowed <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11G4_1_ib_large_elim_allowed_c3]; exact inf3_ib_large_elim_allowed

theorem inf3t_F11G4_1_ib_rec_k_expected : ConLecheX86.Text.F2.fn.ib_rec_k_expected <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11G4_1_ib_rec_k_expected_c3]; exact inf3_ib_rec_k_expected

theorem inf3t_F11Gen1_ib_class_gen_rule : ConLecheX86.Text.F2.fn.ib_class_gen_rule <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Gen1_ib_class_gen_rule_c3]; exact inf3_ib_class_gen_rule

theorem inf3t_F11Gen1_ib_class_majors : ConLecheX86.Text.F2.fn.ib_class_majors <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Gen1_ib_class_majors_c3]; exact inf3_ib_class_majors

theorem inf3t_F11Gen1_ib_class_prefix_binders : ConLecheX86.Text.F2.fn.ib_class_prefix_binders <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Gen1_ib_class_prefix_binders_c3]; exact inf3_ib_class_prefix_binders

theorem inf3t_F11Gen1_ib_class_rec_tys_ok : ConLecheX86.Text.F2.fn.ib_class_rec_tys_ok <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Gen1_ib_class_rec_tys_ok_c3]; exact inf3_ib_class_rec_tys_ok

theorem inf3t_F11Gen1_ib_class_rules_ok : ConLecheX86.Text.F2.fn.ib_class_rules_ok <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Gen1_ib_class_rules_ok_c3]; exact inf3_ib_class_rules_ok

theorem inf3t_F11Gen1_ib_class_seeds : ConLecheX86.Text.F2.fn.ib_class_seeds <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Gen1_ib_class_seeds_c3]; exact inf3_ib_class_seeds

theorem inf3t_F11Gen1_ib_class_stream_recs : ConLecheX86.Text.F2.fn.ib_class_stream_recs <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Gen1_ib_class_stream_recs_c3]; exact inf3_ib_class_stream_recs

theorem inf3t_F11Inst1_ib_check_ind_decl : ConLecheX86.Text.F2.fn.ib_check_ind_decl <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Inst1_ib_check_ind_decl_c3]; exact inf3_ib_check_ind_decl

theorem inf3t_F11IotaRead1_ib_iota_parts_of : ConLecheX86.Text.Version37.fn.ib_iota_parts_of <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11IotaRead1_ib_iota_parts_of_c3]; exact inf3_ib_iota_parts_of

theorem inf3t_F11IotaRead1_ib_iota_rec_of : ConLecheX86.Text.F2.fn.ib_iota_rec_of <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11IotaRead1_ib_iota_rec_of_c3]; exact inf3_ib_iota_rec_of

theorem inf3t_F11IotaRead1_ib_minors_from : ConLecheX86.Text.F2.fn.ib_minors_from <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11IotaRead1_ib_minors_from_c3]; exact inf3_ib_minors_from

theorem inf3t_F11Leaf1_ib_check_struct_doms : ConLecheX86.Text.F2.fn.ib_check_struct_doms <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Leaf1_ib_check_struct_doms_c3]; exact inf3_ib_check_struct_doms

theorem inf3t_F11Leaf1_ib_close_tele : ConLecheX86.Text.F2.fn.ib_close_tele <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Leaf1_ib_close_tele_c3]; exact inf3_ib_close_tele

theorem inf3t_F11Leaf1_ib_field_sorts : ConLecheX86.Text.F2.fn.ib_field_sorts <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Leaf1_ib_field_sorts_c3]; exact inf3_ib_field_sorts

theorem inf3t_F11Leaf1_ib_param_levels : ConLecheX86.Text.F2.fn.ib_param_levels <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Leaf1_ib_param_levels_c3]; exact inf3_ib_param_levels

theorem inf3t_F11Leaf1_ib_struct_ctor_resid : ConLecheX86.Text.F2.fn.ib_struct_ctor_resid <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Leaf1_ib_struct_ctor_resid_c3]; exact inf3_ib_struct_ctor_resid

theorem inf3t_F11Leaf1_ib_whnf_tele : ConLecheX86.Text.Version37.fn.ib_whnf_tele <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Leaf1_ib_whnf_tele_c3]; exact inf3_ib_whnf_tele

theorem inf3t_F11Nctx1_ib_block_nest_ctx : ConLecheX86.Text.F2.fn.ib_block_nest_ctx <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Nctx1_ib_block_nest_ctx_c3]; exact inf3_ib_block_nest_ctx

theorem inf3t_F11Nctx1_ib_check_positivity : ConLecheX86.Text.F2.fn.ib_check_positivity <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Nctx1_ib_check_positivity_c3]; exact inf3_ib_check_positivity

theorem inf3t_F11Nest1_ib_nest_pos : ConLecheX86.Text.F2.fn.ib_nest_pos <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Nest1_ib_nest_pos_c3]; exact inf3_ib_nest_pos

theorem inf3t_F11Nest1_ib_nest_state : ConLecheX86.Text.F2.fn.ib_nest_state <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Nest1_ib_nest_state_c3]; exact inf3_ib_nest_state

theorem inf3t_F11Nest2_ib_nest_container : ConLecheX86.Text.F2.fn.ib_nest_container <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Nest2_ib_nest_container_c3]; exact inf3_ib_nest_container

theorem inf3t_F11Nest2_ib_nest_group : ConLecheX86.Text.F2.fn.ib_nest_group <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Nest2_ib_nest_group_c3]; exact inf3_ib_nest_group

theorem inf3t_F11Nest2_ib_nest_inst_type : ConLecheX86.Text.F2.fn.ib_nest_inst_type <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Nest2_ib_nest_inst_type_c3]; exact inf3_ib_nest_inst_type

theorem inf3t_F11Nroot1_ib_nest_root : ConLecheX86.Text.F2.fn.ib_nest_root <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Nroot1_ib_nest_root_c3]; exact inf3_ib_nest_root

theorem inf3t_F11Nroot1_ib_nest_seeds : ConLecheX86.Text.F2.fn.ib_nest_seeds <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Nroot1_ib_nest_seeds_c3]; exact inf3_ib_nest_seeds

theorem inf3t_F11Nroot1_ib_nest_uniform : ConLecheX86.Text.F2.fn.ib_nest_uniform <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Nroot1_ib_nest_uniform_c3]; exact inf3_ib_nest_uniform

theorem inf3t_F11Stream1_ib_rec_ty_check : ConLecheX86.Text.Version37.fn.ib_rec_ty_check <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Stream1_ib_rec_ty_check_c3]; exact inf3_ib_rec_ty_check

theorem inf3t_F11Stream1_ib_stream_closed : ConLecheX86.Text.F2.fn.ib_stream_closed <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Stream1_ib_stream_closed_c3]; exact inf3_ib_stream_closed

theorem inf3t_F11Stream1_ib_stream_nested_ok : ConLecheX86.Text.Version37.fn.ib_stream_nested_ok <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Stream1_ib_stream_nested_ok_c3]; exact inf3_ib_stream_nested_ok

theorem inf3t_F11Stream1_ib_stream_recs_check : ConLecheX86.Text.F2.fn.ib_stream_recs_check <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Stream1_ib_stream_recs_check_c3]; exact inf3_ib_stream_recs_check

theorem inf3t_F11Stream1_ib_stream_rules_check : ConLecheX86.Text.F2.fn.ib_stream_rules_check <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Stream1_ib_stream_rules_check_c3]; exact inf3_ib_stream_rules_check

theorem inf3t_F11Stream1_ib_stream_rules_shape : ConLecheX86.Text.F2.fn.ib_stream_rules_shape <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Stream1_ib_stream_rules_shape_c3]; exact inf3_ib_stream_rules_shape

theorem inf3t_F11Walk1_ib_mentions_any : ConLecheX86.Text.Version37.fn.ib_mentions_any <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Walk1_ib_mentions_any_c3]; exact inf3_ib_mentions_any

theorem inf3t_F11Walk1_ib_nest_occ : ConLecheX86.Text.Version37.fn.ib_nest_occ <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Walk1_ib_nest_occ_c3]; exact inf3_ib_nest_occ

theorem inf3t_F11Walk2_ib_replace_fvars : ConLecheX86.Text.Version37.fn.ib_replace_fvars <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F11Walk2_ib_replace_fvars_c3]; exact inf3_ib_replace_fvars

theorem inf3t_F1Fast1_st_mk_llist : ConLecheX86.Text.Version37.fn.st_mk_llist <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F1Fast1_st_mk_llist_c3]; exact inf3_st_mk_llist

theorem inf3t_F1Ind_pg_ind : ConLecheX86.Text.F2.fn.pg_ind <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F1Ind_pg_ind_c3]; exact inf3_pg_ind

theorem inf3t_F1Ind_pi_bool : ConLecheX86.Text.Version37.fn.pi_bool <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F1Ind_pi_bool_c3]; exact inf3_pi_bool

theorem inf3t_F1Ind_pi_desc : ConLecheX86.Text.F2.fn.pi_desc <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F1Ind_pi_desc_c3]; exact inf3_pi_desc

theorem inf3t_F1Ind_pi_key : ConLecheX86.Text.Version37.fn.pi_key <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F1Ind_pi_key_c3]; exact inf3_pi_key

theorem inf3t_F1Ind_pi_natlist : ConLecheX86.Text.Version37.fn.pi_natlist <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F1Ind_pi_natlist_c3]; exact inf3_pi_natlist

theorem inf3t_F1Ind_pi_obj : ConLecheX86.Text.Version37.fn.pi_obj <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F1Ind_pi_obj_c3]; exact inf3_pi_obj

theorem inf3t_F1Ind_pi_objlist : ConLecheX86.Text.Version37.fn.pi_objlist <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F1Ind_pi_objlist_c3]; exact inf3_pi_objlist

theorem inf3t_F1Ind_pi_validate : ConLecheX86.Text.F2.fn.pi_validate <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F1Ind_pi_validate_c3]; exact inf3_pi_validate

theorem inf3t_F1Ind_pv_alls : ConLecheX86.Text.F2.fn.pv_alls <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F1Ind_pv_alls_c3]; exact inf3_pv_alls

theorem inf3t_F1Ind_pv_ctors : ConLecheX86.Text.F2.fn.pv_ctors <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F1Ind_pv_ctors_c3]; exact inf3_pv_ctors

theorem inf3t_F1Ind_pv_flags : ConLecheX86.Text.F2.fn.pv_flags <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F1Ind_pv_flags_c3]; exact inf3_pv_flags

theorem inf3t_F1Ind_pv_flat : ConLecheX86.Text.F2.fn.pv_flat <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F1Ind_pv_flat_c3]; exact inf3_pv_flat

theorem inf3t_F1Ind_pv_names_eq : ConLecheX86.Text.F2.fn.pv_names_eq <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F1Ind_pv_names_eq_c3]; exact inf3_pv_names_eq

theorem inf3t_F1Ind_pv_nparams : ConLecheX86.Text.F2.fn.pv_nparams <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F1Ind_pv_nparams_c3]; exact inf3_pv_nparams

theorem inf3t_F1Ind_pv_recs : ConLecheX86.Text.F2.fn.pv_recs <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F1Ind_pv_recs_c3]; exact inf3_pv_recs

theorem inf3t_F1Ind_pv_tele : ConLecheX86.Text.F2.fn.pv_tele <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F1Ind_pv_tele_c3]; exact inf3_pv_tele

theorem inf3t_F1Ind_pv_unsafe : ConLecheX86.Text.F2.fn.pv_unsafe <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F1Ind_pv_unsafe_c3]; exact inf3_pv_unsafe

theorem inf3t_F1Leaf2_ps_nat : ConLecheX86.Text.Version37.fn.ps_nat <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F1Leaf2_ps_nat_c3]; exact inf3_ps_nat

theorem inf3t_F1Leaf2_ps_skip_ws : ConLecheX86.Text.Version37.fn.ps_skip_ws <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F1Leaf2_ps_skip_ws_c3]; exact inf3_ps_skip_ws

theorem inf3t_F1Line1_pg_meta : ConLecheX86.Text.Version37.fn.pg_meta <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F1Line1_pg_meta_c3]; exact inf3_pg_meta

theorem inf3t_F2GenD10_st_gen_fix : ConLecheX86.Text.Version37.fn.st_gen_fix <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F2GenD10_st_gen_fix_c3]; exact inf3_st_gen_fix

theorem inf3t_F2GenD10_st_gen_var : ConLecheX86.Text.Version37.fn.st_gen_var <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F2GenD10_st_gen_var_c3]; exact inf3_st_gen_var

theorem inf3t_F2GenD10_st_intern_str : ConLecheX86.Text.Version37.fn.st_intern_str <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F2GenD10_st_intern_str_c3]; exact inf3_st_intern_str

theorem inf3t_F2GenD10_st_mk_const : ConLecheX86.Text.Version37.fn.st_mk_const <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F2GenD10_st_mk_const_c3]; exact inf3_st_mk_const

theorem inf3t_F2GenD10_st_mk_fvar : ConLecheX86.Text.Version37.fn.st_mk_fvar <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F2GenD10_st_mk_fvar_c3]; exact inf3_st_mk_fvar

theorem inf3t_F2GenD10_st_mk_natlit : ConLecheX86.Text.Version37.fn.st_mk_natlit <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F2GenD10_st_mk_natlit_c3]; exact inf3_st_mk_natlit

theorem inf3t_F2GenD10_st_mk_sort : ConLecheX86.Text.Version37.fn.st_mk_sort <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F2GenD10_st_mk_sort_c3]; exact inf3_st_mk_sort

theorem inf3t_F5B1_abs_range : ConLecheX86.Text.Version37.fn.abs_range <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F5B1_abs_range_c3]; exact inf3_abs_range

theorem inf3t_F5B1_has_loose_bvar : ConLecheX86.Text.F2.fn.has_loose_bvar <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F5B1_has_loose_bvar_c3]; exact inf3_has_loose_bvar

theorem inf3t_F5B1_inst_list : ConLecheX86.Text.F2.fn.inst_list <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F5B1_inst_list_c3]; exact inf3_inst_list

theorem inf3t_F5B1_inst_rev_m : ConLecheX86.Text.Version37.fn.inst_rev_m <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F5B1_inst_rev_m_c3]; exact inf3_inst_rev_m

theorem inf3t_F5B1_mk_app_n : ConLecheX86.Text.Version37.fn.mk_app_n <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F5B1_mk_app_n_c3]; exact inf3_mk_app_n

theorem inf3t_F5B1_spine : ConLecheX86.Text.F2.fn.spine <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F5B1_spine_c3]; exact inf3_spine

theorem inf3t_F7DefeqA2_defeq_list : ConLecheX86.Text.Version37.fn.defeq_list <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F7DefeqA2_defeq_list_c3]; exact inf3_defeq_list

theorem inf3t_F8BMemo1_kr_ctty_get : ConLecheX86.Text.F2.fn.kr_ctty_get <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F8BMemo1_kr_ctty_get_c3]; exact inf3_kr_ctty_get

theorem inf3t_F8BMemo1_kr_ctval_get : ConLecheX86.Text.F2.fn.kr_ctval_get <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F8BMemo1_kr_ctval_get_c3]; exact inf3_kr_ctval_get

theorem inf3t_F8BMemo1_leqv_get : ConLecheX86.Text.F2.fn.leqv_get <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F8BMemo1_leqv_get_c3]; exact inf3_leqv_get

theorem inf3t_F8BMemo1_leqv_put : ConLecheX86.Text.F2.fn.leqv_put <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F8BMemo1_leqv_put_c3]; exact inf3_leqv_put

theorem inf3t_F8BPut1_kr_ctty_put : ConLecheX86.Text.F2.fn.kr_ctty_put <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F8BPut1_kr_ctty_put_c3]; exact inf3_kr_ctty_put

theorem inf3t_F8BPut1_kr_ctval_put : ConLecheX86.Text.F2.fn.kr_ctval_put <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F8BPut1_kr_ctval_put_c3]; exact inf3_kr_ctval_put

theorem inf3t_F9A2_lit_shape_ok : ConLecheX86.Text.Version37.fn.lit_shape_ok <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F9A2_lit_shape_ok_c3]; exact inf3_lit_shape_ok

theorem inf3t_F9A2_lps_nodup : ConLecheX86.Text.F2.fn.lps_nodup <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F9A2_lps_nodup_c3]; exact inf3_lps_nodup

theorem inf3t_F9A2_pin_eq : ConLecheX86.Text.Version37.fn.pin_eq <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F9A2_pin_eq_c3]; exact inf3_pin_eq

theorem inf3t_F9PinsC1_nat_op_certify : ConLecheX86.Text.F2.fn.nat_op_certify <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F9PinsC1_nat_op_certify_c3]; exact inf3_nat_op_certify

theorem inf3t_F9PinsC1_nat_op_guard : ConLecheX86.Text.F2.fn.nat_op_guard <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F9PinsC1_nat_op_guard_c3]; exact inf3_nat_op_guard

theorem inf3t_F9PinsC1_nat_shape : ConLecheX86.Text.F2.fn.nat_shape <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F9PinsC1_nat_shape_c3]; exact inf3_nat_shape

theorem inf3t_F9PinsC1_pin_matches : ConLecheX86.Text.F2.fn.pin_matches <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F9PinsC1_pin_matches_c3]; exact inf3_pin_matches

theorem inf3t_F9PinsC1_pin_term_guard : ConLecheX86.Text.F2.fn.pin_term_guard <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F9PinsC1_pin_term_guard_c3]; exact inf3_pin_term_guard

theorem inf3t_F9PinsC1_reduce_pin : ConLecheX86.Text.F2.fn.reduce_pin <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F9PinsC1_reduce_pin_c3]; exact inf3_reduce_pin

theorem inf3t_F9PinsC1_subst_const0 : ConLecheX86.Text.Version37.fn.subst_const0 <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.F9PinsC1_subst_const0_c3]; exact inf3_subst_const0

theorem inf3t_G5c1_inst_lparams : ConLecheX86.Text.Version37.fn.inst_lparams <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.G5c1_inst_lparams_c3]; exact inf3_inst_lparams

theorem inf3t_G6a1_env_find : ConLecheX86.Text.F2.fn.env_find <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.G6a1_env_find_c3]; exact inf3_env_find

theorem inf3t_G6a1_ovl_pop_to : ConLecheX86.Text.Version37.fn.ovl_pop_to <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.G6a1_ovl_pop_to_c3]; exact inf3_ovl_pop_to

theorem inf3t_G6a1_ovl_push : ConLecheX86.Text.Version37.fn.ovl_push <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.G6a1_ovl_push_c3]; exact inf3_ovl_push

theorem inf3t_G7a1_former_sort_loop : ConLecheX86.Text.Version37.fn.former_sort_loop <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.G7a1_former_sort_loop_c3]; exact inf3_former_sort_loop

theorem inf3t_G7a1_struct_eta_cert : ConLecheX86.Text.F2.fn.struct_eta_cert <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.G7a1_struct_eta_cert_c3]; exact inf3_struct_eta_cert

theorem inf3t_G7a1_struct_eta_expand : ConLecheX86.Text.Version37.fn.struct_eta_expand <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.G7a1_struct_eta_expand_c3]; exact inf3_struct_eta_expand

theorem inf3t_G7a1_struct_eta_full : ConLecheX86.Text.F2.fn.struct_eta_full <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.G7a1_struct_eta_full_c3]; exact inf3_struct_eta_full

theorem inf3t_G7c1_rec_eta_cert : ConLecheX86.Text.F2.fn.rec_eta_cert <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.G7c1_rec_eta_cert_c3]; exact inf3_rec_eta_cert

theorem inf3t_G7c1_rec_eta_tele : ConLecheX86.Text.Version37.fn.rec_eta_tele <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.G7c1_rec_eta_tele_c3]; exact inf3_rec_eta_tele

theorem inf3t_G7e2_iota_rec_at : ConLecheX86.Text.F2.fn.iota_rec_at <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.G7e2_iota_rec_at_c3]; exact inf3_iota_rec_at

theorem inf3t_G7e2_str_lit_to_ctor : ConLecheX86.Text.F2.fn.str_lit_to_ctor <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.G7e2_str_lit_to_ctor_c3]; exact inf3_str_lit_to_ctor

theorem inf3t_G7eIR1_iota_rec : ConLecheX86.Text.Version37.fn.iota_rec <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.G7eIR1_iota_rec_c3]; exact inf3_iota_rec

theorem inf3t_G9a1_check_constant_val : ConLecheX86.Text.Version37.fn.check_constant_val <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.G9a1_check_constant_val_c3]; exact inf3_check_constant_val

theorem inf3t_G9c1_all_lparams_defined : ConLecheX86.Text.Version37.fn.all_lparams_defined <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.G9c1_all_lparams_defined_c3]; exact inf3_all_lparams_defined

theorem inf3t_G9c1_consts_resolve : ConLecheX86.Text.Version37.fn.consts_resolve <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.G9c1_consts_resolve_c3]; exact inf3_consts_resolve

theorem inf3t_G9c1_unres_class : ConLecheX86.Text.Version37.fn.unres_class <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.G9c1_unres_class_c3]; exact inf3_unres_class

theorem inf3t_IbParams1_ib_params_ok : ConLecheX86.Text.F2.fn.ib_params_ok <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.IbParams1_ib_params_ok_c3]; exact inf3_ib_params_ok

theorem inf3t_IbTpd1_ib_target_params_defeq : ConLecheX86.Text.F2.fn.ib_target_params_defeq <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.IbTpd1_ib_target_params_defeq_c3]; exact inf3_ib_target_params_defeq

theorem inf3t_InstRev3_st_mk_app : ConLecheX86.Text.Version37.fn.st_mk_app <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.InstRev3_st_mk_app_c3]; exact inf3_st_mk_app

theorem inf3t_InstRev3_st_mk_bvar : ConLecheX86.Text.Version37.fn.st_mk_bvar <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.InstRev3_st_mk_bvar_c3]; exact inf3_st_mk_bvar

theorem inf3t_InstRev3_st_mk_lam : ConLecheX86.Text.Version37.fn.st_mk_lam <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.InstRev3_st_mk_lam_c3]; exact inf3_st_mk_lam

theorem inf3t_InstRev3_st_mk_let : ConLecheX86.Text.Version37.fn.st_mk_let <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.InstRev3_st_mk_let_c3]; exact inf3_st_mk_let

theorem inf3t_InstRev3_st_mk_pi : ConLecheX86.Text.Version37.fn.st_mk_pi <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.InstRev3_st_mk_pi_c3]; exact inf3_st_mk_pi

theorem inf3t_InstRev3_st_mk_proj : ConLecheX86.Text.Version37.fn.st_mk_proj <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.InstRev3_st_mk_proj_c3]; exact inf3_st_mk_proj

theorem inf3t_InstRev3_walk_wrap : ConLecheX86.Text.F2.fn.walk_wrap <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.InstRev3_walk_wrap_c3]; exact inf3_walk_wrap

theorem inf3t_Lps_lps_eq : ConLecheX86.Text.F2.fn.lps_eq <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Lps_lps_eq_c3]; exact inf3_lps_eq

theorem inf3t_Lps_lps_has : ConLecheX86.Text.F2.fn.lps_has <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Lps_lps_has_c3]; exact inf3_lps_has

theorem inf3t_Lvl1_lvl_equiv : ConLecheX86.Text.Version37.fn.lvl_equiv <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Lvl1_lvl_equiv_c3]; exact inf3_lvl_equiv

theorem inf3t_Lvl1_lvl_equiv_list : ConLecheX86.Text.F2.fn.lvl_equiv_list <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Lvl1_lvl_equiv_list_c3]; exact inf3_lvl_equiv_list

theorem inf3t_Lvl1_lvl_leq : ConLecheX86.F2.Prove.Lvl.Leq.leqText <:+: ConLecheX86.Text.Version37.code := inf3_lvl_leq

theorem inf3t_Lvl1_lvl_simplify : ConLecheX86.Text.F2.fn.lvl_simplify <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Lvl1_lvl_simplify_c3]; exact inf3_lvl_simplify

theorem inf3t_Lvl1_lvl_subst : ConLecheX86.Text.Version37.fn.lvl_subst <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Lvl1_lvl_subst_c3]; exact inf3_lvl_subst

theorem inf3t_Lvl1_lvl_zeroness : ConLecheX86.Text.Version37.fn.lvl_zeroness <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Lvl1_lvl_zeroness_c3]; exact inf3_lvl_zeroness

theorem inf3t_Lvl2_lvl_zero_where_zero : ConLecheX86.Text.Version37.fn.lvl_zero_where_zero <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Lvl2_lvl_zero_where_zero_c3]; exact inf3_lvl_zero_where_zero

theorem inf3t_Pa1_pa_app : ConLecheX86.Text.Version37.fn.pa_app <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_pa_app_c3]; exact inf3_pa_app

theorem inf3t_Pa1_pa_bvar : ConLecheX86.Text.Version37.fn.pa_bvar <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_pa_bvar_c3]; exact inf3_pa_bvar

theorem inf3t_Pa1_pa_const : ConLecheX86.Text.Version37.fn.pa_const <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_pa_const_c3]; exact inf3_pa_const

theorem inf3t_Pa1_pa_decl : ConLecheX86.Text.Version37.fn.pa_decl <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_pa_decl_c3]; exact inf3_pa_decl

theorem inf3t_Pa1_pa_ind : ConLecheX86.Text.Version37.fn.pa_ind <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_pa_ind_c3]; exact inf3_pa_ind

theorem inf3t_Pa1_pa_ind_build : ConLecheX86.Text.F2.fn.pa_ind_build <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_pa_ind_build_c3]; exact inf3_pa_ind_build

theorem inf3t_Pa1_pa_ind_res : ConLecheX86.Text.Version37.fn.pa_ind_res <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_pa_ind_res_c3]; exact inf3_pa_ind_res

theorem inf3t_Pa1_pa_lam : ConLecheX86.Text.Version37.fn.pa_lam <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_pa_lam_c3]; exact inf3_pa_lam

theorem inf3t_Pa1_pa_let : ConLecheX86.Text.Version37.fn.pa_let <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_pa_let_c3]; exact inf3_pa_let

theorem inf3t_Pa1_pa_limax : ConLecheX86.Text.Version37.fn.pa_limax <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_pa_limax_c3]; exact inf3_pa_limax

theorem inf3t_Pa1_pa_lmax : ConLecheX86.Text.Version37.fn.pa_lmax <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_pa_lmax_c3]; exact inf3_pa_lmax

theorem inf3t_Pa1_pa_lparam : ConLecheX86.Text.Version37.fn.pa_lparam <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_pa_lparam_c3]; exact inf3_pa_lparam

theorem inf3t_Pa1_pa_lps : ConLecheX86.Text.Version37.fn.pa_lps <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_pa_lps_c3]; exact inf3_pa_lps

theorem inf3t_Pa1_pa_lsucc : ConLecheX86.Text.Version37.fn.pa_lsucc <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_pa_lsucc_c3]; exact inf3_pa_lsucc

theorem inf3t_Pa1_pa_natval : ConLecheX86.Text.Version37.fn.pa_natval <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_pa_natval_c3]; exact inf3_pa_natval

theorem inf3t_Pa1_pa_nnum : ConLecheX86.Text.Version37.fn.pa_nnum <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_pa_nnum_c3]; exact inf3_pa_nnum

theorem inf3t_Pa1_pa_nstr : ConLecheX86.Text.Version37.fn.pa_nstr <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_pa_nstr_c3]; exact inf3_pa_nstr

theorem inf3t_Pa1_pa_pi : ConLecheX86.Text.Version37.fn.pa_pi <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_pa_pi_c3]; exact inf3_pa_pi

theorem inf3t_Pa1_pa_proj : ConLecheX86.Text.Version37.fn.pa_proj <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_pa_proj_c3]; exact inf3_pa_proj

theorem inf3t_Pa1_pa_push : ConLecheX86.Text.F2.fn.pa_push <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_pa_push_c3]; exact inf3_pa_push

theorem inf3t_Pa1_pa_rlist : ConLecheX86.Text.Version37.fn.pa_rlist <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_pa_rlist_c3]; exact inf3_pa_rlist

theorem inf3t_Pa1_pa_sort : ConLecheX86.Text.Version37.fn.pa_sort <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_pa_sort_c3]; exact inf3_pa_sort

theorem inf3t_Pa1_pa_strval : ConLecheX86.Text.Version37.fn.pa_strval <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_pa_strval_c3]; exact inf3_pa_strval

theorem inf3t_Pa1_st_gen_fix : ConLecheX86.Text.Version37.fn.st_gen_fix <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_st_gen_fix_c3]; exact inf3_st_gen_fix

theorem inf3t_Pa1_st_mk_limax : ConLecheX86.Text.Version37.fn.st_mk_limax <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_st_mk_limax_c3]; exact inf3_st_mk_limax

theorem inf3t_Pa1_st_mk_lmax : ConLecheX86.Text.Version37.fn.st_mk_lmax <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_st_mk_lmax_c3]; exact inf3_st_mk_lmax

theorem inf3t_Pa1_st_mk_lparam : ConLecheX86.Text.F2.fn.st_mk_lparam <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_st_mk_lparam_c3]; exact inf3_st_mk_lparam

theorem inf3t_Pa1_st_mk_lsucc : ConLecheX86.Text.Version37.fn.st_mk_lsucc <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_st_mk_lsucc_c3]; exact inf3_st_mk_lsucc

theorem inf3t_Pa1_st_mk_lzero : ConLecheX86.Text.Version37.fn.st_mk_lzero <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_st_mk_lzero_c3]; exact inf3_st_mk_lzero

theorem inf3t_Pa1_st_mk_nanon : ConLecheX86.Text.F2.fn.st_mk_nanon <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_st_mk_nanon_c3]; exact inf3_st_mk_nanon

theorem inf3t_Pa1_st_mk_nstr : ConLecheX86.Text.Version37.fn.st_mk_nstr <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3.Pa1_st_mk_nstr_c3]; exact inf3_st_mk_nstr

theorem inf3t_Checker2_abs_range : ConLecheX86.Text.Version37.fn.abs_range <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.F2.Compose.CutTieC3C2.abs_range_c3c2]; exact inf3_abs_range

end ConLecheX86.F2.Compose.Placed3
