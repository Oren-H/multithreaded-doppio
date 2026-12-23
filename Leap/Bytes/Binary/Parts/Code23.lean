module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code23

The parts from 362 on, before 368, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code362 : Laid false labels text 119295 ConLecheX86.Text.Version14.fn.ps_lines.seg1 120436 :=
  .of_fast binary_wf (by decide +kernel)

theorem code363 : Laid false labels text 120436 ConLecheX86.Text.Version14.fn.ps_lines.seg2 121624 :=
  .of_fast binary_wf (by decide +kernel)

theorem code364 : Laid false labels text 121624 ConLecheX86.Text.Version14.fn.ps_lines.seg3 122831 :=
  .of_fast binary_wf (by decide +kernel)

theorem code365 : Laid false labels text 122831 ConLecheX86.Text.Version14.fn.ps_lines.seg4 124086 :=
  .of_fast binary_wf (by decide +kernel)

theorem code366 : Laid false labels text 124086 ConLecheX86.Text.Version14.fn.ps_lines.seg5 125325 :=
  .of_fast binary_wf (by decide +kernel)

theorem code367 : Laid false labels text 125325 ConLecheX86.Text.Version14.fn.ps_lines.seg6 126431 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
