module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open F11G0_1 from "../text/F11G0_1/MANIFEST"
  sha256 "1ccf9942976f15173a0155ecb1be78c51aaadd38ef85c0748c55796c6fcc16e7"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["cl_exhausted", "has_loose_bvar", "ib_strip_pis_body", "lps_has"]

end ConLecheX86.Text
