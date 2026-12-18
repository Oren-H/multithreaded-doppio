module

public import AsmRead

/-!
# The assembly text of the checker, as Lean reads it

`text/e358ed43/` holds a MANIFEST and the 380 files it names. The command below checks the MANIFEST against its
sha256, each file against its line of the MANIFEST, and gives every label, instruction and table line to Kraken's
own parser. Declared under `ConLecheX86.Text.F2`: `code`, `rodata`, `labels`, `rodataLabels`, `fns`, `lines`,
`rodataLines`, `manifestSha`, `files`, and `fn.<stem>` for each file. The statements name `code` and `rodata`.
-/

@[expose] public section

namespace ConLecheX86.Text

asm_text F2 from "../text/e358ed43/MANIFEST"
  sha256 "e358ed4365afbd489bd8cfe4740950b48dce6638eb649dbf85eb8aea67176408"
  allowed "../tools/asmread/allowed-instructions.tsv"

end ConLecheX86.Text
