module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code10

The parts from 140 on, before 153, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code140 : Laid false labels text 45189 ConLecheX86.Text.Version9.fn.ib_nest_pos.seg2 46121 :=
  .of_fast binary_wf (by decide +kernel)

theorem code141 : Laid false labels text 46121 ConLecheX86.Text.Version9.fn.ib_nest_pos.seg3 46452 :=
  .of_fast binary_wf (by decide +kernel)

theorem code142 : Laid false labels text 46452 ConLecheX86.Text.Version9.fn.ib_nest_root 46605 :=
  .of_fast binary_wf (by decide +kernel)

theorem code143 : Laid false labels text 46605 ConLecheX86.Text.Version9.fn.ib_nest_seeds 46756 :=
  .of_fast binary_wf (by decide +kernel)

theorem code144 : Laid false labels text 46756 ConLecheX86.Text.Version9.fn.ib_nest_state 47396 :=
  .of_fast binary_wf (by decide +kernel)

theorem code145 : Laid false labels text 47396 ConLecheX86.Text.Version9.fn.ib_nest_uniform 47700 :=
  .of_fast binary_wf (by decide +kernel)

theorem code146 : Laid false labels text 47700 ConLecheX86.Text.Version9.fn.ib_open_pis 47860 :=
  .of_fast binary_wf (by decide +kernel)

theorem code147 : Laid false labels text 47860 ConLecheX86.Text.Version9.fn.ib_param_levels 47968 :=
  .of_fast binary_wf (by decide +kernel)

theorem code148 : Laid false labels text 47968 ConLecheX86.Text.Version9.fn.ib_params_ok 48082 :=
  .of_fast binary_wf (by decide +kernel)

theorem code149 : Laid false labels text 48082 ConLecheX86.Text.Version9.fn.ib_pi_binders 48171 :=
  .of_fast binary_wf (by decide +kernel)

theorem code150 : Laid false labels text 48171 ConLecheX86.Text.Version9.fn.ib_read_block.seg0 49080 :=
  .of_fast binary_wf (by decide +kernel)

theorem code151 : Laid false labels text 49080 ConLecheX86.Text.Version9.fn.ib_read_block.seg1 49087 :=
  .of_fast binary_wf (by decide +kernel)

theorem code152 : Laid false labels text 49087 ConLecheX86.Text.Version9.fn.ib_rec_fire 49489 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
