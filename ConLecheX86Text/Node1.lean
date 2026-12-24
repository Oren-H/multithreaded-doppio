module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open Node1 from "../text/Node1/MANIFEST"
  sha256 "fa2937a65be7e7a38db089f8d299f2ab03d05b2d679e5305b16f553b8f395f43"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["cl_decline", "cl_exhausted", "nat_divmod", "nat_mul1add", "pilot_nat_add", "st_mk_bignat", "st_mk_natlit"]

end ConLecheX86.Text
