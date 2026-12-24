module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open F11G0_1 from "../text/F11G0_1/MANIFEST"
  sha256 "35075754625210f2e990c3449ec2a9284f2094202eb752260060c524fea8798c"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["cl_exhausted", "lps_has"]

end ConLecheX86.Text
