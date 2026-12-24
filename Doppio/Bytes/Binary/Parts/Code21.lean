module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version26

/-!
# A text over the bytes of its section: Code21

The parts from 381 on, before 388, of the 537 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code381 : Laid false labels text 142065 ConLecheX86.Text.Version26.fn.ps_plain.seg5 143335 :=
  .of_fast binary_wf (by decide +kernel)

theorem code382 : Laid false labels text 143335 ConLecheX86.Text.Version26.fn.ps_plain.seg6 144520 :=
  .of_fast binary_wf (by decide +kernel)

theorem code383 : Laid false labels text 144520 ConLecheX86.Text.Version26.fn.ps_plain.seg7 145574 :=
  .of_fast binary_wf (by decide +kernel)

theorem code384 : Laid false labels text 145574 ConLecheX86.Text.Version26.fn.ps_plain.seg8 146649 :=
  .of_fast binary_wf (by decide +kernel)

theorem code385 : Laid false labels text 146649 ConLecheX86.Text.Version26.fn.ps_plain.seg9 147801 :=
  .of_fast binary_wf (by decide +kernel)

theorem code386 : Laid false labels text 147801 ConLecheX86.Text.Version26.fn.ps_plain.seg10 148976 :=
  .of_fast binary_wf (by decide +kernel)

theorem code387 : Laid false labels text 148976 ConLecheX86.Text.Version26.fn.ps_plain.seg11 150150 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
