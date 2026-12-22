module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open Lvl1 from "../text/Lvl1/MANIFEST"
  sha256 "6f2b286fbcdc10e4102720c1ca6d709266b81d59d5f7b58b1c3c109721c371ee"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["cl_exhausted"]

end ConLecheX86.Text
