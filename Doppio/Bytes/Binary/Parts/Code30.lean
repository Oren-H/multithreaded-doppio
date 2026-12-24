module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version26

/-!
# A text over the bytes of its section: Code30

The parts from 520 on, before 528, of the 537 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code520 : Laid false labels text 206855 ConLecheX86.Text.Version26.fn.ps_lines.seg3 208080 :=
  .of_fast binary_wf (by decide +kernel)

theorem code521 : Laid false labels text 208080 ConLecheX86.Text.Version26.fn.ps_lines.seg4 209306 :=
  .of_fast binary_wf (by decide +kernel)

theorem code522 : Laid false labels text 209306 ConLecheX86.Text.Version26.fn.ps_lines.seg5 210578 :=
  .of_fast binary_wf (by decide +kernel)

theorem code523 : Laid false labels text 210578 ConLecheX86.Text.Version26.fn.ps_lines.seg6 211822 :=
  .of_fast binary_wf (by decide +kernel)

theorem code524 : Laid false labels text 211822 ConLecheX86.Text.Version26.fn.ps_lines.seg7 212883 :=
  .of_fast binary_wf (by decide +kernel)

theorem code525 : Laid false labels text 212883 ConLecheX86.Text.Version26.fn.ps_lines.seg8 213949 :=
  .of_fast binary_wf (by decide +kernel)

theorem code526 : Laid false labels text 213949 ConLecheX86.Text.Version26.fn.ps_lines.seg9 215160 :=
  .of_fast binary_wf (by decide +kernel)

theorem code527 : Laid false labels text 215160 ConLecheX86.Text.Version26.fn.ps_lines.seg10 216324 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
