module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open F1Ind from "../text/F1Ind/MANIFEST"
  sha256 "a025b9eaa61a52b01bfb3639e54809e93bc0b2f66b426d255c3db74a07d2b90d"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["cl_decline", "cl_exhausted", "cl_reject", "pi_obj", "ps_skip_ws"]

end ConLecheX86.Text
