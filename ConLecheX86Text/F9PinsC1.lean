module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open F9PinsC1 from "../text/F9PinsC1/MANIFEST"
  sha256 "ac0013f2327d96116e9cced0b2840cf0be143abf2416a237fc4a2cbbf3331df9"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["lps_eq"]

end ConLecheX86.Text
