module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open F11Nroot1 from "../text/F11Nroot1/MANIFEST"
  sha256 "2528992da92ae53f3f7a4e80cd42a10c234a3af43a6833238bb0b6539d71a113"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["cl_exhausted", "cl_reject", "ib_nest_canon_crest", "ib_nest_occ", "inst_lparams"]

end ConLecheX86.Text
