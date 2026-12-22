module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open F11Nest2 from "../text/F11Nest2/MANIFEST"
  sha256 "355fca1872443a31b48fd9566992ad69cabb8f831d65076cf1906099e0041c7f"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["ib_alloc", "ib_inst_pis_with", "st_mk_fvar"]

end ConLecheX86.Text
