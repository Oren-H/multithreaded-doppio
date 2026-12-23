module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code24

The parts from 368 on, before 376, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code368 : Laid false labels text 126431 ConLecheX86.Text.Version14.fn.ps_lines.seg7 127482 :=
  .of_fast binary_wf (by decide +kernel)

theorem code369 : Laid false labels text 127482 ConLecheX86.Text.Version14.fn.ps_lines.seg8 128644 :=
  .of_fast binary_wf (by decide +kernel)

theorem code370 : Laid false labels text 128644 ConLecheX86.Text.Version14.fn.ps_lines.seg9 129791 :=
  .of_fast binary_wf (by decide +kernel)

theorem code371 : Laid false labels text 129791 ConLecheX86.Text.Version14.fn.ps_lines.seg10 130953 :=
  .of_fast binary_wf (by decide +kernel)

theorem code372 : Laid false labels text 130953 ConLecheX86.Text.Version14.fn.ps_lines.seg11 131246 :=
  .of_fast binary_wf (by decide +kernel)

theorem code373 : Laid false labels text 131246 ConLecheX86.Text.Version14.fn.ps_nat 131562 :=
  .of_fast binary_wf (by decide +kernel)

theorem code374 : Laid false labels text 131562 ConLecheX86.Text.Version14.fn.ps_skip_ws 131592 :=
  .of_fast binary_wf (by decide +kernel)

theorem code375 : Laid false labels text 131592 ConLecheX86.Text.Version14.fn.ps_str.seg0 132590 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
