module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open Node1 from "../text/Node1/MANIFEST"
  sha256 "ba1afeb05147a9fe44fa90909957d78f03776ba700d6fb050b46d0d5cd9a7ef4"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["cl_decline", "cl_exhausted", "nat_divmod", "nat_mul", "nat_mul1add", "pilot_nat_add", "st_mk_bignat", "st_mk_natlit"]

end ConLecheX86.Text
