module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open G6b1 from "../text/G6b1/MANIFEST"
  sha256 "4f9668ce9418af27e49d299d0d6dfbbfa1281be69243a90e299552615ff0e5da"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["cl_exhausted", "cl_reject", "env_install_cv", "env_lit_res", "st_mk_app", "st_mk_bvar", "st_mk_lam", "st_mk_lparam"]

end ConLecheX86.Text
