module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open F11IotaRead1 from "../text/F11IotaRead1/MANIFEST"
  sha256 "9502c5ad81cf40652fa7abc7d453a9109e9743f7160bade7b158a84d00f445e9"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["ib_ann_eq", "ib_lvl_eq", "ib_strip_pis", "lps_eq"]

end ConLecheX86.Text
