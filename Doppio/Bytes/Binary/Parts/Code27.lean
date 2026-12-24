module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version37

/-!
# A text over the bytes of its section: Code27

The parts from 522 on, before 531, of the 580 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code522 : Laid false labels text 210198 ConLecheX86.Text.Version37.fn.ps_lines.seg3 211428 :=
  .of_fast binary_wf (by decide +kernel)

theorem code523 : Laid false labels text 211428 ConLecheX86.Text.Version37.fn.ps_lines.seg4 212652 :=
  .of_fast binary_wf (by decide +kernel)

theorem code524 : Laid false labels text 212652 ConLecheX86.Text.Version37.fn.ps_lines.seg5 213912 :=
  .of_fast binary_wf (by decide +kernel)

theorem code525 : Laid false labels text 213912 ConLecheX86.Text.Version37.fn.ps_lines.seg6 215153 :=
  .of_fast binary_wf (by decide +kernel)

theorem code526 : Laid false labels text 215153 ConLecheX86.Text.Version37.fn.ps_lines.seg7 216253 :=
  .of_fast binary_wf (by decide +kernel)

theorem code527 : Laid false labels text 216253 ConLecheX86.Text.Version37.fn.ps_lines.seg8 217318 :=
  .of_fast binary_wf (by decide +kernel)

theorem code528 : Laid false labels text 217318 ConLecheX86.Text.Version37.fn.ps_lines.seg9 218499 :=
  .of_fast binary_wf (by decide +kernel)

theorem code529 : Laid false labels text 218499 ConLecheX86.Text.Version37.fn.ps_lines.seg10 219645 :=
  .of_fast binary_wf (by decide +kernel)

theorem code530 : Laid false labels text 219645 ConLecheX86.Text.Version37.fn.ps_lines.seg11 220875 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
