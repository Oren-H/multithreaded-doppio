module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open F11Class1 from "../text/F11Class1/MANIFEST"
  sha256 "9edc25eb3f960da08a7a70f19f315ade19a042946cbe77ff60cc4f1860a1203c"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["ib_alloc", "ib_open_pis"]

end ConLecheX86.Text
