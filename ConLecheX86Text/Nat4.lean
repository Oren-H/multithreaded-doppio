module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text Nat4 from "../text/Nat4/MANIFEST"
  sha256 "ef4cbc012aa414447cdf71987ccc41c3e652d48d86c1c4937869ed91759eb3bd"
  allowed "../tools/asmread/allowed-instructions.tsv"

end ConLecheX86.Text
