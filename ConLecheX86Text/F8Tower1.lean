module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open F8Tower1 from "../text/F8Tower1/MANIFEST"
  sha256 "2982e47f8b00b4b0f82426c1669a3058250c68df745355131f97145e22801aa1"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["kr_fresh", "lm_get"]

end ConLecheX86.Text
