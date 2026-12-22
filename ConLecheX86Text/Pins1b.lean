module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open Pins1b from "../text/Pins1b/MANIFEST"
  sha256 "94a9728b46f9ee2cda61566a8ec53fedd5d328edbcbad1a76615421fb5000c04"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["cl_exhausted"]

end ConLecheX86.Text
