module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code12

The parts from 189 on, before 198, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code189 : Laid false labels text 61036 ConLecheX86.Text.Version14.fn.infer.seg2 61957 :=
  .of_fast binary_wf (by decide +kernel)

theorem code190 : Laid false labels text 61957 ConLecheX86.Text.Version14.fn.infer.seg3 62911 :=
  .of_fast binary_wf (by decide +kernel)

theorem code191 : Laid false labels text 62911 ConLecheX86.Text.Version14.fn.infer.seg4 63898 :=
  .of_fast binary_wf (by decide +kernel)

theorem code192 : Laid false labels text 63898 ConLecheX86.Text.Version14.fn.infer.seg5 63993 :=
  .of_fast binary_wf (by decide +kernel)

theorem code193 : Laid false labels text 63993 ConLecheX86.Text.Version14.fn.inst_lift.seg0 64877 :=
  .of_fast binary_wf (by decide +kernel)

theorem code194 : Laid false labels text 64877 ConLecheX86.Text.Version14.fn.inst_lift.seg1 65223 :=
  .of_fast binary_wf (by decide +kernel)

theorem code195 : Laid false labels text 65223 ConLecheX86.Text.Version14.fn.inst_list 65228 :=
  .of_fast binary_wf (by decide +kernel)

theorem code196 : Laid false labels text 65228 ConLecheX86.Text.Version14.fn.inst_lparams.seg0 66141 :=
  .of_fast binary_wf (by decide +kernel)

theorem code197 : Laid false labels text 66141 ConLecheX86.Text.Version14.fn.inst_lparams.seg1 66194 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
