module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open G7c1 from "../text/G7c1/MANIFEST"
  sha256 "8bf704d41bc443c8e035d98f202b36c8ddd9705ea0d4bd73faed13f38ccf624a"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["cl_decline", "cl_exhausted", "const_val_at", "env_find", "inst1_m", "inst_rev_range_m", "iota_rec", "kr_wcore_get", "kr_wcore_put", "lit_ok", "mk_app_n", "nat_binop", "nat_succ", "reduce_proj", "spine_fill", "spine_len", "st_mk_natlit", "whnf"]

end ConLecheX86.Text
