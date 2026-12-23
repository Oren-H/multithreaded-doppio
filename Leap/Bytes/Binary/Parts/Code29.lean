module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code29

The parts from 448 on, before 455, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code448 : Laid false labels text 153065 ConLecheX86.Text.Version14.fn.wm_run.seg1 154104 :=
  .of_fast binary_wf (by decide +kernel)

theorem code449 : Laid false labels text 154104 ConLecheX86.Text.Version14.fn.wm_run.seg2 155029 :=
  .of_fast binary_wf (by decide +kernel)

theorem code450 : Laid false labels text 155029 ConLecheX86.Text.Version14.fn.wm_run.seg3 155972 :=
  .of_fast binary_wf (by decide +kernel)

theorem code451 : Laid false labels text 155972 ConLecheX86.Text.Version14.fn.wm_run.seg4 156898 :=
  .of_fast binary_wf (by decide +kernel)

theorem code452 : Laid false labels text 156898 ConLecheX86.Text.Version14.fn.wm_run.seg5 157557 :=
  .of_fast binary_wf (by decide +kernel)

theorem code453 : Laid false labels text 157557 ConLecheX86.Text.Version14.fn.wm_iota 157938 :=
  .of_fast binary_wf (by decide +kernel)

theorem code454 : Laid false labels text 157938 ConLecheX86.Text.Version14.fn.wscoped 158332 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
