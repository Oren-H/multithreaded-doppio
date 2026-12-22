module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open G7b1 from "../text/G7b1/MANIFEST"
  sha256 "779c98ce530033a44269bd385e9e5263f1788d8c35c6825b49cef555c9824587"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["cl_exhausted", "defeq", "infer", "inst_list", "walk_wrap"]

end ConLecheX86.Text
