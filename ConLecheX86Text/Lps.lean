module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text Lps from "../text/Lps/MANIFEST"
  sha256 "55f529f328c1bd5086ff26dfc0ba5135bbfa7869775eeb7e296740a5f91de7f3"
  allowed "../tools/asmread/allowed-instructions.tsv"

end ConLecheX86.Text
