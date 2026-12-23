module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code09

The parts from 142 on, before 159, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code142 : Laid false labels text 46751 ConLecheX86.Text.Version14.fn.ib_nest_pos.seg3 47082 :=
  .of_fast binary_wf (by decide +kernel)

theorem code143 : Laid false labels text 47082 ConLecheX86.Text.Version14.fn.ib_nest_root 47235 :=
  .of_fast binary_wf (by decide +kernel)

theorem code144 : Laid false labels text 47235 ConLecheX86.Text.Version14.fn.ib_nest_seeds 47386 :=
  .of_fast binary_wf (by decide +kernel)

theorem code145 : Laid false labels text 47386 ConLecheX86.Text.Version14.fn.ib_nest_state 48026 :=
  .of_fast binary_wf (by decide +kernel)

theorem code146 : Laid false labels text 48026 ConLecheX86.Text.Version14.fn.ib_nest_uniform 48330 :=
  .of_fast binary_wf (by decide +kernel)

theorem code147 : Laid false labels text 48330 ConLecheX86.Text.Version14.fn.ib_open_pis 48490 :=
  .of_fast binary_wf (by decide +kernel)

theorem code148 : Laid false labels text 48490 ConLecheX86.Text.Version14.fn.ib_param_levels 48598 :=
  .of_fast binary_wf (by decide +kernel)

theorem code149 : Laid false labels text 48598 ConLecheX86.Text.Version14.fn.ib_params_ok 48712 :=
  .of_fast binary_wf (by decide +kernel)

theorem code150 : Laid false labels text 48712 ConLecheX86.Text.Version14.fn.ib_pi_binders 48801 :=
  .of_fast binary_wf (by decide +kernel)

theorem code151 : Laid false labels text 48801 ConLecheX86.Text.Version14.fn.ib_read_block.seg0 49710 :=
  .of_fast binary_wf (by decide +kernel)

theorem code152 : Laid false labels text 49710 ConLecheX86.Text.Version14.fn.ib_read_block.seg1 49717 :=
  .of_fast binary_wf (by decide +kernel)

theorem code153 : Laid false labels text 49717 ConLecheX86.Text.Version14.fn.ib_rec_fire 50119 :=
  .of_fast binary_wf (by decide +kernel)

theorem code154 : Laid false labels text 50119 ConLecheX86.Text.Version14.fn.ib_rec_k_expected 50215 :=
  .of_fast binary_wf (by decide +kernel)

theorem code155 : Laid false labels text 50215 ConLecheX86.Text.Version14.fn.ib_rec_target 50308 :=
  .of_fast binary_wf (by decide +kernel)

theorem code156 : Laid false labels text 50308 ConLecheX86.Text.Version14.fn.ib_rec_ty_check 50606 :=
  .of_fast binary_wf (by decide +kernel)

theorem code157 : Laid false labels text 50606 ConLecheX86.Text.Version14.fn.ib_reduce_members 50960 :=
  .of_fast binary_wf (by decide +kernel)

theorem code158 : Laid false labels text 50960 ConLecheX86.Text.Version14.fn.ib_replace_apps 51530 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
