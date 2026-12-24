module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open Checker3C16 from "../text/Checker3C16/MANIFEST"
  sha256 "fedbf8bb2c428b7a5e5409082564848bb3dfd94c018f6ae2752a373d364a743a"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["cl_exhausted", "ps_str"]

end ConLecheX86.Text
