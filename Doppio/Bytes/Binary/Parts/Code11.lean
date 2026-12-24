module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version26

/-!
# A text over the bytes of its section: Code11

The parts from 205 on, before 213, of the 537 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code205 : Laid false labels text 73107 ConLecheX86.Text.Version26.fn.inst_rev_m.seg2 73995 :=
  .of_fast binary_wf (by decide +kernel)

theorem code206 : Laid false labels text 73995 ConLecheX86.Text.Version26.fn.inst_rev_m.seg3 74912 :=
  .of_fast binary_wf (by decide +kernel)

theorem code207 : Laid false labels text 74912 ConLecheX86.Text.Version26.fn.inst_rev_m.seg4 75835 :=
  .of_fast binary_wf (by decide +kernel)

theorem code208 : Laid false labels text 75835 ConLecheX86.Text.Version26.fn.inst_rev_m.seg5 76752 :=
  .of_fast binary_wf (by decide +kernel)

theorem code209 : Laid false labels text 76752 ConLecheX86.Text.Version26.fn.inst_rev_m.seg6 77553 :=
  .of_fast binary_wf (by decide +kernel)

theorem code210 : Laid false labels text 77553 ConLecheX86.Text.Version26.fn.inst_rev_m.seg7 77692 :=
  .of_fast binary_wf (by decide +kernel)

theorem code211 : Laid false labels text 77692 ConLecheX86.Text.Version26.fn.inst_lr.seg0 78755 :=
  .of_fast binary_wf (by decide +kernel)

theorem code212 : Laid false labels text 78755 ConLecheX86.Text.Version26.fn.inst_lr.seg1 79724 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
