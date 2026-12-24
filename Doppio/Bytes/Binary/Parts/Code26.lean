module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version26

/-!
# A text over the bytes of its section: Code26

The parts from 467 on, before 474, of the 537 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code467 : Laid false labels text 178155 ConLecheX86.Text.Version26.fn.wm_run.seg0 179043 :=
  .of_fast binary_wf (by decide +kernel)

theorem code468 : Laid false labels text 179043 ConLecheX86.Text.Version26.fn.wm_run.seg1 180066 :=
  .of_fast binary_wf (by decide +kernel)

theorem code469 : Laid false labels text 180066 ConLecheX86.Text.Version26.fn.wm_run.seg2 181121 :=
  .of_fast binary_wf (by decide +kernel)

theorem code470 : Laid false labels text 181121 ConLecheX86.Text.Version26.fn.wm_run.seg3 182073 :=
  .of_fast binary_wf (by decide +kernel)

theorem code471 : Laid false labels text 182073 ConLecheX86.Text.Version26.fn.wm_run.seg4 183018 :=
  .of_fast binary_wf (by decide +kernel)

theorem code472 : Laid false labels text 183018 ConLecheX86.Text.Version26.fn.wm_run.seg5 183994 :=
  .of_fast binary_wf (by decide +kernel)

theorem code473 : Laid false labels text 183994 ConLecheX86.Text.Version26.fn.wm_run.seg6 184836 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
