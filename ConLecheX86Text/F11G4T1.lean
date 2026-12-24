module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open F11G4T1 from "../text/F11G4T1/MANIFEST"
  sha256 "4243edfcda15a02ad821ec89ec234563b428060ae90d229f14301b332c7760e1"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["cl_reject"]

end ConLecheX86.Text
