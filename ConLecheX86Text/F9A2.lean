module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open F9A2 from "../text/F9A2/MANIFEST"
  sha256 "f3440138631273a666aba63ff66c85f524cf0b21290aa88a7585f02995245d8f"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["cl_exhausted", "env_find", "lps_eq", "pin_eqe"]

end ConLecheX86.Text
