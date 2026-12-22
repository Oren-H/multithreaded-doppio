module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open FrMain2 from "../text/FrMain2/MANIFEST"
  sha256 "ef1068eca088a3c16135b88ebb69148a4a42fd21981fbd2a1813db298522d439"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["bi_init", "cl_exhausted", "fr_parse", "fr_reset_ids", "pn_init", "pr_prepare"]

end ConLecheX86.Text
