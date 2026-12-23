module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code31

The parts from 471 on, before 483, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code471 : Laid false labels text 163333 ConLecheX86.Text.Version14.fn.sg_gates.seg0 164253 :=
  .of_fast binary_wf (by decide +kernel)

theorem code472 : Laid false labels text 164253 ConLecheX86.Text.Version14.fn.sg_gates.seg1 164326 :=
  .of_fast binary_wf (by decide +kernel)

theorem code473 : Laid false labels text 164326 ConLecheX86.Text.Version14.fn.decl_gate 164569 :=
  .of_fast binary_wf (by decide +kernel)

theorem code474 : Laid false labels text 164569 ConLecheX86.Text.Version14.fn.pn_data 164569 :=
  .of_fast binary_wf (by decide +kernel)

theorem code475 : Laid false labels text 164569 ConLecheX86.Text.Version14.fn.lpu 165284 :=
  .of_fast binary_wf (by decide +kernel)

theorem code476 : Laid false labels text 165284 ConLecheX86.Text.Version14.fn.dom_match 165873 :=
  .of_fast binary_wf (by decide +kernel)

theorem code477 : Laid false labels text 165873 ConLecheX86.Text.Version14.fn.st_gen_var_ls 166098 :=
  .of_fast binary_wf (by decide +kernel)

theorem code478 : Laid false labels text 166098 ConLecheX86.Text.Version14.fn.inst_lparams_x.seg0 166991 :=
  .of_fast binary_wf (by decide +kernel)

theorem code479 : Laid false labels text 166991 ConLecheX86.Text.Version14.fn.inst_lparams_x.seg1 167244 :=
  .of_fast binary_wf (by decide +kernel)

theorem code480 : Laid false labels text 167244 ConLecheX86.Text.Version14.fn.dom_match_go0 167418 :=
  .of_fast binary_wf (by decide +kernel)

theorem code481 : Laid false labels text 167418 ConLecheX86.Text.Version14.fn.lpu2 168164 :=
  .of_fast binary_wf (by decide +kernel)

theorem code482 : Laid false labels text 168164 ConLecheX86.Text.Version14.fn.pwm_put 168270 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
