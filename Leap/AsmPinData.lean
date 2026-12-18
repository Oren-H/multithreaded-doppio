module

public import Leap.AsmReader

/-!
# The pin data of the assembly, read once

`checker/asm/pn_data.s` is a file of tables only: con-leche's pin data (its four pin files, each after its byte
length) as data lines. The command below checks the file against its sha256 and reads it once, into declarations
under `ConLecheX86.Text.PinData_cce042ec` (`body`, `labels`, `lines`, `align`, `alignLine`, `bytes`, `count`,
`file`, `sha`); `Leap/Asm.lean` takes them when it reads the whole set. `PinData_cce042ec` is the name the proofs
use for this block.
-/

@[expose] public section

namespace ConLecheX86.Text

asm_file PinData_cce042ec from "../checker/asm/pn_data.s"
  sha256 "e3685573a54efde430a797a3fc2f3e304acdedb6b978a8b36bf07405b052a1ef"

end ConLecheX86.Text
