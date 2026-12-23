module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open Checker5 from "../text/Checker5/MANIFEST"
  sha256 "7a12fda67b00304c08c63e0b749bd53ece1d800a5b75f9b672cd7dd046ef4eba"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["check_axiom", "check_defn_val", "check_opaque_val", "check_quot", "check_thm_val", "cl_decline", "cl_exhausted", "cl_reject", "defeq", "env_find", "env_find_table", "fr_parse", "fr_reset_ids", "has_loose_bvar_in", "ib_ann_eq", "ib_block_nest_ctx", "ib_check_block_classes", "ib_check_ctors", "ib_check_ind_decl", "ib_check_inds", "ib_check_positivity", "ib_class_seeds", "ib_flags_at", "ib_fvar_range", "ib_lvl_eq", "ib_nest_seeds", "ib_replace_fvars", "ib_strip_lams_body", "ib_strip_pis", "ib_target_abs", "infer", "lvl_zeroness", "nat_divmod", "nat_mul", "nat_shape", "pa_app", "pa_bvar", "pa_const", "pa_decl", "pa_ind", "pa_lam", "pa_let", "pa_limax", "pa_lmax", "pa_lparam", "pa_lsucc", "pa_natval", "pa_nnum", "pa_nstr", "pa_pi", "pa_proj", "pa_sort", "pa_strval", "pg_ind", "pg_meta", "pi_bool", "pi_key", "pi_natlist", "pilot_nat_add", "pin_eqe", "pn_entry", "pn_init", "pn_lit", "pn_sarr", "pn_str", "pr_prepare", "ps_nat", "ps_skip_ws", "st_intern_str", "st_mk_app", "st_mk_bignat", "st_mk_bvar", "st_mk_const", "st_mk_fvar", "st_mk_lam", "st_mk_llist", "st_mk_lmax", "st_mk_lparam", "st_mk_lsucc", "st_mk_lzero", "st_mk_nanon", "st_mk_natlit", "st_mk_nstr", "st_mk_pi", "st_mk_sort"]

end ConLecheX86.Text
