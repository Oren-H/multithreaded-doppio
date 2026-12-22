module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all Leap.Start.Text

/-!
# A text over the bytes of its section: Start00

The parts from 0 on, before 1, of the 1 parts of `Leap.Bytes.Binary.startCode`, laid over the section `startText`.
Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem start0 : Laid false labels startText 0 ConLecheX86.Text.Start.fn._start 841 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
