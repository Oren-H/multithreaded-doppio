module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code14

The parts from 191 on, before 198, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code191 : Laid false labels text 62707 ConLecheX86.Text.Version9.fn.inst_lift 63461 :=
  .of_fast binary_wf (by decide +kernel)

theorem code192 : Laid false labels text 63461 ConLecheX86.Text.Version9.fn.inst_list 63466 :=
  .of_fast binary_wf (by decide +kernel)

theorem code193 : Laid false labels text 63466 ConLecheX86.Text.Version9.fn.inst_lparams 64369 :=
  .of_fast binary_wf (by decide +kernel)

theorem code194 : Laid false labels text 64369 ConLecheX86.Text.Version9.fn.inst_rev 64986 :=
  .of_fast binary_wf (by decide +kernel)

theorem code195 : Laid false labels text 64986 ConLecheX86.Text.Version9.fn.inst_rev_m.seg0 65846 :=
  .of_fast binary_wf (by decide +kernel)

theorem code196 : Laid false labels text 65846 ConLecheX86.Text.Version9.fn.inst_rev_m.seg1 66756 :=
  .of_fast binary_wf (by decide +kernel)

theorem code197 : Laid false labels text 66756 ConLecheX86.Text.Version9.fn.inst_rev_m.seg2 67684 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
