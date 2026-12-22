module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open Checker3C16 from "../text/Checker3C16/MANIFEST"
  sha256 "0f82ed8577f35bc3be65214c74f6d712d0595d612d02ae08e150d18f269018bd"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["cl_exhausted", "pg_line", "ps_lines", "ps_str"]

end ConLecheX86.Text
