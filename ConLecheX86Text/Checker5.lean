module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open Checker5 from "../text/Checker5/MANIFEST"
  sha256 "5832e7c4ffe7e057847c05b0fb42704f6fdb5baaca2548599789cc2bc17c1d8a"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["check_axiom", "check_defn_val", "check_opaque_val", "check_quot", "check_thm_val", "cl_decline", "cl_exhausted", "cl_reject", "defeq", "env_find", "env_find_table", "has_loose_bvar_in", "ib_ann_eq", "ib_block_nest_ctx", "ib_check_block_classes", "ib_check_ctors", "ib_check_ind_decl", "ib_check_inds", "ib_check_positivity", "ib_class_seeds", "ib_flags_at", "ib_fvar_range", "ib_lvl_eq", "ib_nest_seeds", "ib_replace_fvars", "ib_strip_lams_body", "ib_strip_pis", "ib_target_abs", "infer", "lvl_zeroness", "nat_divmod", "pilot_nat_add", "pin_eqe", "st_mk_bignat", "st_mk_natlit"]

end ConLecheX86.Text
