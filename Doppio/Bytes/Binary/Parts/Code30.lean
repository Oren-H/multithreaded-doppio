module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version30

/-!
# A text over the bytes of its section: Code30

The parts from 522 on, before 530, of the 545 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code522 : Laid false labels text 209305 ConLecheX86.Text.Version30.fn.ps_lines.seg5 210565 :=
  .of_fast binary_wf (by decide +kernel)

theorem code523 : Laid false labels text 210565 ConLecheX86.Text.Version30.fn.ps_lines.seg6 211806 :=
  .of_fast binary_wf (by decide +kernel)

theorem code524 : Laid false labels text 211806 ConLecheX86.Text.Version30.fn.ps_lines.seg7 212906 :=
  .of_fast binary_wf (by decide +kernel)

theorem code525 : Laid false labels text 212906 ConLecheX86.Text.Version30.fn.ps_lines.seg8 213971 :=
  .of_fast binary_wf (by decide +kernel)

theorem code526 : Laid false labels text 213971 ConLecheX86.Text.Version30.fn.ps_lines.seg9 215161 :=
  .of_fast binary_wf (by decide +kernel)

theorem code527 : Laid false labels text 215161 ConLecheX86.Text.Version30.fn.ps_lines.seg10 216321 :=
  .of_fast binary_wf (by decide +kernel)

theorem code528 : Laid false labels text 216321 ConLecheX86.Text.Version30.fn.ps_lines.seg11 217554 :=
  .of_fast binary_wf (by decide +kernel)

theorem code529 : Laid false labels text 217554 ConLecheX86.Text.Version30.fn.ps_lines.seg12 218756 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
