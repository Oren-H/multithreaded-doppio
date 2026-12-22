module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open F11G4_1 from "../text/F11G4_1/MANIFEST"
  sha256 "3edcf73e67a8de482c74f07c1bd36c3319677f0998cb383476caab74694a0b77"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["cl_reject", "ib_alloc", "ib_flags_at", "ib_strip_lams_body"]

end ConLecheX86.Text
