module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open G6b2 from "../text/G6b2/MANIFEST"
  sha256 "54bc56acc43d877805fbf6092446ffddc29ddef6ace755bcc291b733935305ff"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["env_lit_res"]

end ConLecheX86.Text
