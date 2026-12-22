module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open InstRev3 from "../text/InstRev3/MANIFEST"
  sha256 "3af41b737d63cd4aede89cceed64e75b84da39ae22140c1340e33d812458c0b7"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["cl_exhausted"]

end ConLecheX86.Text
