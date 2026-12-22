module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open Pa1 from "../text/Pa1/MANIFEST"
  sha256 "76b92c10227196fa44837be7a43c9afc5f92e286e8b23a72d33d599cb526f6c1"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["cl_decline", "cl_exhausted", "pa_lps"]

end ConLecheX86.Text
