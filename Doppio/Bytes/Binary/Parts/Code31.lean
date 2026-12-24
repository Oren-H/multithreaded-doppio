module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version26

/-!
# A text over the bytes of its section: Code31

The parts from 528 on, before 537, of the 537 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code528 : Laid false labels text 216324 ConLecheX86.Text.Version26.fn.ps_lines.seg11 217564 :=
  .of_fast binary_wf (by decide +kernel)

theorem code529 : Laid false labels text 217564 ConLecheX86.Text.Version26.fn.ps_lines.seg12 218744 :=
  .of_fast binary_wf (by decide +kernel)

theorem code530 : Laid false labels text 218744 ConLecheX86.Text.Version26.fn.ps_lines.seg13 219939 :=
  .of_fast binary_wf (by decide +kernel)

theorem code531 : Laid false labels text 219939 ConLecheX86.Text.Version26.fn.ps_lines.seg14 221092 :=
  .of_fast binary_wf (by decide +kernel)

theorem code532 : Laid false labels text 221092 ConLecheX86.Text.Version26.fn.ps_lines.seg15 222269 :=
  .of_fast binary_wf (by decide +kernel)

theorem code533 : Laid false labels text 222269 ConLecheX86.Text.Version26.fn.ps_lines.seg16 223364 :=
  .of_fast binary_wf (by decide +kernel)

theorem code534 : Laid false labels text 223364 ConLecheX86.Text.Version26.fn.ps_lines.seg17 223602 :=
  .of_fast binary_wf (by decide +kernel)

theorem code535 : Laid false labels text 223602 ConLecheX86.Text.Version26.fn.msk_off 223676 :=
  .of_fast binary_wf (by decide +kernel)

theorem code536 : Laid false labels text 223676 ConLecheX86.Text.Version26.fn.st_app_far 223812 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
