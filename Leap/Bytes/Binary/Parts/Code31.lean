module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code31

The parts from 447 on, before 458, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code447 : Laid false labels text 141097 ConLecheX86.Text.Version9.fn.sg_gates.seg1 141170 :=
  .of_fast binary_wf (by decide +kernel)

theorem code448 : Laid false labels text 141170 ConLecheX86.Text.Version9.fn.decl_gate 141413 :=
  .of_fast binary_wf (by decide +kernel)

theorem code449 : Laid false labels text 141413 ConLecheX86.Text.Version9.fn.pn_data 141413 :=
  .of_fast binary_wf (by decide +kernel)

theorem code450 : Laid false labels text 141413 ConLecheX86.Text.Version9.fn.lpu 142128 :=
  .of_fast binary_wf (by decide +kernel)

theorem code451 : Laid false labels text 142128 ConLecheX86.Text.Version9.fn.dom_match 142717 :=
  .of_fast binary_wf (by decide +kernel)

theorem code452 : Laid false labels text 142717 ConLecheX86.Text.Version9.fn.st_gen_var_ls 142942 :=
  .of_fast binary_wf (by decide +kernel)

theorem code453 : Laid false labels text 142942 ConLecheX86.Text.Version9.fn.inst_lparams_x.seg0 143835 :=
  .of_fast binary_wf (by decide +kernel)

theorem code454 : Laid false labels text 143835 ConLecheX86.Text.Version9.fn.inst_lparams_x.seg1 144088 :=
  .of_fast binary_wf (by decide +kernel)

theorem code455 : Laid false labels text 144088 ConLecheX86.Text.Version9.fn.dom_match_go0 144262 :=
  .of_fast binary_wf (by decide +kernel)

theorem code456 : Laid false labels text 144262 ConLecheX86.Text.Version9.fn.lpu2 145008 :=
  .of_fast binary_wf (by decide +kernel)

theorem code457 : Laid false labels text 145008 ConLecheX86.Text.Version9.fn.pwm_put 145114 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
