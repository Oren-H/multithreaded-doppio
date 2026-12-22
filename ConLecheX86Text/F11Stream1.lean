module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open F11Stream1 from "../text/F11Stream1/MANIFEST"
  sha256 "7495de0bcd0d04f25ee24ec542dd9062cb94baf6f393f157d313849a198f8ed4"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["cl_exhausted", "cl_reject", "defeq", "ib_rec_k_expected", "ib_rec_ty_check", "ib_rule_binds", "ib_stream_nested_ok", "ib_stream_pre", "infer"]

end ConLecheX86.Text
