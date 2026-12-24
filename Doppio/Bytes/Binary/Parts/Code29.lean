module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version30

/-!
# A text over the bytes of its section: Code29

The parts from 512 on, before 522, of the 545 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code512 : Laid false labels text 199724 ConLecheX86.Text.Version30.fn.cap_again.seg0 200926 :=
  .of_fast binary_wf (by decide +kernel)

theorem code513 : Laid false labels text 200926 ConLecheX86.Text.Version30.fn.cap_again.seg1 201410 :=
  .of_fast binary_wf (by decide +kernel)

theorem code514 : Laid false labels text 201410 ConLecheX86.Text.Version30.fn.cap_zero_side 202116 :=
  .of_fast binary_wf (by decide +kernel)

theorem code515 : Laid false labels text 202116 ConLecheX86.Text.Version30.fn.pa_byteval 202227 :=
  .of_fast binary_wf (by decide +kernel)

theorem code516 : Laid false labels text 202227 ConLecheX86.Text.Version30.fn.pa_decl 202984 :=
  .of_fast binary_wf (by decide +kernel)

theorem code517 : Laid false labels text 202984 ConLecheX86.Text.Version30.fn.ps_lines.seg0 204602 :=
  .of_fast binary_wf (by decide +kernel)

theorem code518 : Laid false labels text 204602 ConLecheX86.Text.Version30.fn.ps_lines.seg1 205688 :=
  .of_fast binary_wf (by decide +kernel)

theorem code519 : Laid false labels text 205688 ConLecheX86.Text.Version30.fn.ps_lines.seg2 206851 :=
  .of_fast binary_wf (by decide +kernel)

theorem code520 : Laid false labels text 206851 ConLecheX86.Text.Version30.fn.ps_lines.seg3 208081 :=
  .of_fast binary_wf (by decide +kernel)

theorem code521 : Laid false labels text 208081 ConLecheX86.Text.Version30.fn.ps_lines.seg4 209305 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
