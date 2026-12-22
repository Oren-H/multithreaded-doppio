module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open F11Inst1 from "../text/F11Inst1/MANIFEST"
  sha256 "9631138337688e195c746cd8442f2876c45e86110cd3102a6d1a7e0d63f5f00c"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["ib_alloc", "ib_caps_at", "ib_crec_make", "ib_is_rec", "ib_rec_fire", "ovl_push"]

end ConLecheX86.Text
