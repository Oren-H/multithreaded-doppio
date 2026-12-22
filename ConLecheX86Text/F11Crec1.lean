module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open F11Crec1 from "../text/F11Crec1/MANIFEST"
  sha256 "59297f1f3f947571f5225e5e444ebfe71f1c350cfb68498d1b5dee3424893944"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["cl_exhausted"]

end ConLecheX86.Text
