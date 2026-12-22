module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open F1Leaf2 from "../text/F1Leaf2/MANIFEST"
  sha256 "60cc22a6f6effd54e68c3bd8e1a7bec4e91eb6b74ebf1599f83ef3964e5a6383"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["cl_exhausted", "cl_reject"]

end ConLecheX86.Text
