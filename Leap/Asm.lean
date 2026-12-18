module

public import Leap.AsmReader
public import Leap.AsmPinData
import all Leap.AsmPinData

/-!
# The assembly of the checker, as Lean reads it

`checker/asm/` holds a MANIFEST and the 383 files it names. The command below checks the MANIFEST against its
sha256, each file against its line of the MANIFEST, and gives every label, instruction and table line to Kraken's
own parser. One file, the pin data `pn_data.s`, is read once in `Leap/AsmPinData.lean` and taken from there
(`files [PinData_cce042ec]`). Declared under `ConLecheX86.Text.Version5`: `code`, `rodata`, `labels`,
`rodataLabels`, `fns`, `lines`, `rodataLines`, `manifestSha`, `files`, and `fn.<stem>` for each file. The statements
name `code` and `rodata`.
-/

@[expose] public section

namespace ConLecheX86.Text

asm_text Version5 from "../checker/asm/MANIFEST"
  sha256 "8ff517e5a07ea2a670d3fc62a11e2c333e7b55092bd81e5846f80350bdb795ae"
  allowed "AsmReader/allowed-instructions.tsv"
  files [PinData_cce042ec]

end ConLecheX86.Text
