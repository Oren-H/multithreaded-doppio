module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code11

The parts from 177 on, before 189, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code177 : Laid false labels text 55860 ConLecheX86.Text.Version14.fn.ib_target_major_nfs 56032 :=
  .of_fast binary_wf (by decide +kernel)

theorem code178 : Laid false labels text 56032 ConLecheX86.Text.Version14.fn.ib_target_major_of 56683 :=
  .of_fast binary_wf (by decide +kernel)

theorem code179 : Laid false labels text 56683 ConLecheX86.Text.Version14.fn.ib_target_outside_inst 56875 :=
  .of_fast binary_wf (by decide +kernel)

theorem code180 : Laid false labels text 56875 ConLecheX86.Text.Version14.fn.ib_target_params_defeq 57265 :=
  .of_fast binary_wf (by decide +kernel)

theorem code181 : Laid false labels text 57265 ConLecheX86.Text.Version14.fn.ib_target_pi_doms_with 57409 :=
  .of_fast binary_wf (by decide +kernel)

theorem code182 : Laid false labels text 57409 ConLecheX86.Text.Version14.fn.ib_target_pins.seg0 58402 :=
  .of_fast binary_wf (by decide +kernel)

theorem code183 : Laid false labels text 58402 ConLecheX86.Text.Version14.fn.ib_target_pins.seg1 58679 :=
  .of_fast binary_wf (by decide +kernel)

theorem code184 : Laid false labels text 58679 ConLecheX86.Text.Version14.fn.ib_walk_fuel 58977 :=
  .of_fast binary_wf (by decide +kernel)

theorem code185 : Laid false labels text 58977 ConLecheX86.Text.Version14.fn.ib_whnf_tele 59133 :=
  .of_fast binary_wf (by decide +kernel)

theorem code186 : Laid false labels text 59133 ConLecheX86.Text.Version14.fn.ib_with_sort 59229 :=
  .of_fast binary_wf (by decide +kernel)

theorem code187 : Laid false labels text 59229 ConLecheX86.Text.Version14.fn.infer.seg0 60054 :=
  .of_fast binary_wf (by decide +kernel)

theorem code188 : Laid false labels text 60054 ConLecheX86.Text.Version14.fn.infer.seg1 61036 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
