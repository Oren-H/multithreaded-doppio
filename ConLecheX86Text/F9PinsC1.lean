module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open F9PinsC1 from "../text/F9PinsC1/MANIFEST"
  sha256 "51a8723127100f9b7e918db3c4c41167ec9278c0fa39f4e2db9a8627e939e48d"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["cl_decline", "cl_exhausted", "cl_reject", "consts_resolve", "defeq", "dm_cert_check", "dm_tp_check", "dm_tp_guard", "env_find", "lps_eq", "nat_shape", "pn_entry", "pn_lit", "pn_sarr", "pn_str", "pn_variant", "ps_nat", "st_intern_str", "st_mk_app", "st_mk_nanon", "st_mk_nstr", "subst_const0", "subst_const_all", "walk_wrap"]

end ConLecheX86.Text
