module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open F2 from "../text/F2/MANIFEST"
  sha256 "45dbdcd4ed9c55d7494e87e956edbb1deb0aadf097aa37da80d63d2d73e178e7"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["abs1", "abs_range", "all_lparams_defined", "check_axiom", "check_constant_val", "check_defn_val", "check_opaque_val", "check_quot", "check_thm_val", "cl_exhausted", "consts_resolve", "defeq", "defeq_list", "env_lit_res", "ib_class_of_motive_var", "ib_class_read_slots", "ib_drop_vars", "ib_family_key_checks", "ib_rec_ty_check", "ib_reduce_members", "ib_replace_fvars", "ib_stream_pre", "ib_target_pins", "ib_whnf_tele", "infer", "inst1_m", "inst_lift", "inst_lparams", "inst_rev_range_m", "iota_rec", "kr_fresh", "lazy_delta_step", "lift_loose", "lit_shape_ok", "lvl_equiv", "lvl_leq", "lvl_zeroness", "mk_app_n", "nat_big", "nat_divmod", "nat_sub", "ovl_pop_to", "ovl_push", "pa_lps", "pi_obj", "pilot_nat_add", "pin_eqe", "pn_blob", "pn_variant", "ps_nat", "ps_skip_ws", "ps_str", "rec_eta_tele", "reduce_proj", "rule_get", "rule_put", "st_gen_fix", "st_intern_str", "st_mk_app", "st_mk_bignat", "st_mk_const", "st_mk_fvar", "st_mk_lam", "st_mk_let", "st_mk_limax", "st_mk_llist", "st_mk_lmax", "st_mk_lsucc", "st_mk_lzero", "st_mk_natlit", "st_mk_nstr", "st_mk_pi", "st_mk_proj", "st_mk_sort", "struct_eta_expand", "subst_const0", "unit_like_loop", "whnf"]

end ConLecheX86.Text
