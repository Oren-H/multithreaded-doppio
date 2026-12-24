module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version30

/-!
# A text over the bytes of its section: Code11

The parts from 205 on, before 214, of the 545 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code205 : Laid false labels text 73109 ConLecheX86.Text.Version30.fn.inst_rev_m.seg2 74001 :=
  .of_fast binary_wf (by decide +kernel)

theorem code206 : Laid false labels text 74001 ConLecheX86.Text.Version30.fn.inst_rev_m.seg3 74914 :=
  .of_fast binary_wf (by decide +kernel)

theorem code207 : Laid false labels text 74914 ConLecheX86.Text.Version30.fn.inst_rev_m.seg4 75832 :=
  .of_fast binary_wf (by decide +kernel)

theorem code208 : Laid false labels text 75832 ConLecheX86.Text.Version30.fn.inst_rev_m.seg5 76755 :=
  .of_fast binary_wf (by decide +kernel)

theorem code209 : Laid false labels text 76755 ConLecheX86.Text.Version30.fn.inst_rev_m.seg6 77536 :=
  .of_fast binary_wf (by decide +kernel)

theorem code210 : Laid false labels text 77536 ConLecheX86.Text.Version30.fn.inst_rev_m.seg7 77692 :=
  .of_fast binary_wf (by decide +kernel)

theorem code211 : Laid false labels text 77692 ConLecheX86.Text.Version30.fn.inst_lr.seg0 78755 :=
  .of_fast binary_wf (by decide +kernel)

theorem code212 : Laid false labels text 78755 ConLecheX86.Text.Version30.fn.inst_lr.seg1 79724 :=
  .of_fast binary_wf (by decide +kernel)

theorem code213 : Laid false labels text 79724 ConLecheX86.Text.Version30.fn.inst_lr.seg2 80686 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
