module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text InstRev3 from "../text/InstRev3/MANIFEST"
  sha256 "3ec9f6e0a2fa878f4f58161423781e9ea67a1a70309bd847c9a8d4bdeded85ed"
  allowed "../tools/asmread/allowed-instructions.tsv"

end ConLecheX86.Text
