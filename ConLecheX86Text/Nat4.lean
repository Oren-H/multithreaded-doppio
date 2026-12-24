module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text Nat4 from "../text/Nat4/MANIFEST"
  sha256 "0cc893e4fee61e787d922e5711020588326b4da4381b2950afc475335cc38e1c"
  allowed "../tools/asmread/allowed-instructions.tsv"

end ConLecheX86.Text
