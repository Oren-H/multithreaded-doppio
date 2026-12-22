module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open F11Tbl1 from "../text/F11Tbl1/MANIFEST"
  sha256 "cddae71ef830e1a3bccc9e91bcea4cab07b1e5f4eb0c50654c2bc18e35df761b"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["all_lparams_defined", "cl_exhausted", "cl_reject", "consts_resolve", "env_find", "env_find_table", "has_loose_bvar_in"]

end ConLecheX86.Text
