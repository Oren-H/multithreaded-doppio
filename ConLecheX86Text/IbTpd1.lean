module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open IbTpd1 from "../text/IbTpd1/MANIFEST"
  sha256 "ff56cc46667b2ceea0755f8f2410ae562e618d7ed18aa4c7bf0ddc4c75aa65af"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["defeq", "has_loose_bvar_in", "ib_fvar_range", "ib_replace_fvars", "ib_target_abs", "infer"]

end ConLecheX86.Text
