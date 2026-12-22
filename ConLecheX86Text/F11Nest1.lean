module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open F11Nest1 from "../text/F11Nest1/MANIFEST"
  sha256 "40ee4aedc2a9945ae4db20a63e3cb537122474c6315cb75193441d0124250219"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["cl_exhausted", "ib_alloc", "ib_fvar_range", "ib_replace_fvars"]

end ConLecheX86.Text
