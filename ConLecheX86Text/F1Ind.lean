module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open F1Ind from "../text/F1Ind/MANIFEST"
  sha256 "e1901075d781fb72b34e88ae6ab4f2e1f429456db1f0d448e944c18d0ff0c071"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["cl_decline", "cl_exhausted", "cl_reject"]

end ConLecheX86.Text
