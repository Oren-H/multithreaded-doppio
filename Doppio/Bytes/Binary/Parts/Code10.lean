module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version37

/-!
# A text over the bytes of its section: Code10

The parts from 204 on, before 213, of the 580 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code204 : Laid false labels text 74577 ConLecheX86.Text.Version37.fn.inst_rev_m.seg1 75597 :=
  .of_fast binary_wf (by decide +kernel)

theorem code205 : Laid false labels text 75597 ConLecheX86.Text.Version37.fn.inst_rev_m.seg2 76502 :=
  .of_fast binary_wf (by decide +kernel)

theorem code206 : Laid false labels text 76502 ConLecheX86.Text.Version37.fn.inst_rev_m.seg3 77433 :=
  .of_fast binary_wf (by decide +kernel)

theorem code207 : Laid false labels text 77433 ConLecheX86.Text.Version37.fn.inst_rev_m.seg4 78366 :=
  .of_fast binary_wf (by decide +kernel)

theorem code208 : Laid false labels text 78366 ConLecheX86.Text.Version37.fn.inst_rev_m.seg5 79286 :=
  .of_fast binary_wf (by decide +kernel)

theorem code209 : Laid false labels text 79286 ConLecheX86.Text.Version37.fn.inst_rev_m.seg6 80152 :=
  .of_fast binary_wf (by decide +kernel)

theorem code210 : Laid false labels text 80152 ConLecheX86.Text.Version37.fn.inst_rev_m.seg7 80489 :=
  .of_fast binary_wf (by decide +kernel)

theorem code211 : Laid false labels text 80489 ConLecheX86.Text.Version37.fn.inst_lr.seg0 81552 :=
  .of_fast binary_wf (by decide +kernel)

theorem code212 : Laid false labels text 81552 ConLecheX86.Text.Version37.fn.inst_lr.seg1 82520 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
