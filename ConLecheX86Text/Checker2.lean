module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open Checker2 from "../text/Checker2/MANIFEST"
  sha256 "b63836abc32cd847a6252e74c6cfd6443d44477d9bb5af34a6a40cd0fe6f06eb"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["kr_fresh"]

end ConLecheX86.Text
