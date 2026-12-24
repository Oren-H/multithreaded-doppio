module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all Doppio.Start.Text

/-!
# A text over the bytes of its section: StartRodata00

The parts from 0 on, before 2, of the 2 parts of `Doppio.Bytes.Binary.startTables`, laid over the section
`startRodata`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem startRodata0 : Laid true labels startRodata 0 ConLecheX86.Text.Start.rodata.seg0 247 :=
  .of_fast binary_wf (by decide +kernel)

theorem startRodata1 : Laid true labels startRodata 247 ConLecheX86.Text.Start.rodata.seg1 493 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
