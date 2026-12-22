module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open F2 from "../text/F2/MANIFEST"
  sha256 "c813a36adb938afa2ef8eed8e2f90ec308f2f4067d3e5571b6038d8d06162aca"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["abs1", "abs_range", "all_lparams_defined", "check_axiom", "check_defn_val", "check_opaque_val", "check_quot", "check_thm_val", "const_ty_at", "consts_resolve", "cv_resolve", "defeq", "defeq_list", "env_lit_res", "former_never_zero", "ib_class_read_slots", "ib_drop_vars", "ib_family_key_checks", "ib_rec_ty_check", "ib_reduce_members", "ib_stream_pre", "ib_target_pins", "ib_whnf_tele", "infer", "inst1_m", "inst_lift", "inst_lparams", "inst_rev_range_m", "kr_fresh", "kr_x_put", "lazy_delta_step", "lift_loose", "lit_shape_ok", "lvl_equiv", "lvl_leq", "lvl_subst", "mk_app_n", "nat_big", "pa_lps", "pg_line", "pi_obj", "pn_dump", "prepare_major", "prop_pw", "ps_lines", "ps_nat", "ps_skip_ws", "ps_str", "reduce_proj", "st_gen_fix", "st_gen_var", "st_mk_app", "st_mk_const", "st_mk_fvar", "st_mk_lam", "st_mk_let", "st_mk_limax", "st_mk_llist", "st_mk_lmax", "st_mk_lsucc", "st_mk_lzero", "st_mk_natlit", "st_mk_nstr", "st_mk_pi", "st_mk_proj", "st_mk_sort", "subst_const0", "unit_like_loop", "whnf"]

end ConLecheX86.Text
