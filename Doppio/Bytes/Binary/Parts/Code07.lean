module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version26

/-!
# A text over the bytes of its section: Code07

The parts from 141 on, before 157, of the 537 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code141 : Laid false labels text 46798 ConLecheX86.Text.Version26.fn.ib_nest_occ 47142 :=
  .of_fast binary_wf (by decide +kernel)

theorem code142 : Laid false labels text 47142 ConLecheX86.Text.Version26.fn.ib_nest_pos.seg0 48002 :=
  .of_fast binary_wf (by decide +kernel)

theorem code143 : Laid false labels text 48002 ConLecheX86.Text.Version26.fn.ib_nest_pos.seg1 48834 :=
  .of_fast binary_wf (by decide +kernel)

theorem code144 : Laid false labels text 48834 ConLecheX86.Text.Version26.fn.ib_nest_pos.seg2 49766 :=
  .of_fast binary_wf (by decide +kernel)

theorem code145 : Laid false labels text 49766 ConLecheX86.Text.Version26.fn.ib_nest_pos.seg3 50097 :=
  .of_fast binary_wf (by decide +kernel)

theorem code146 : Laid false labels text 50097 ConLecheX86.Text.Version26.fn.ib_nest_root 50250 :=
  .of_fast binary_wf (by decide +kernel)

theorem code147 : Laid false labels text 50250 ConLecheX86.Text.Version26.fn.ib_nest_seeds 50401 :=
  .of_fast binary_wf (by decide +kernel)

theorem code148 : Laid false labels text 50401 ConLecheX86.Text.Version26.fn.ib_nest_state 51041 :=
  .of_fast binary_wf (by decide +kernel)

theorem code149 : Laid false labels text 51041 ConLecheX86.Text.Version26.fn.ib_nest_uniform 51345 :=
  .of_fast binary_wf (by decide +kernel)

theorem code150 : Laid false labels text 51345 ConLecheX86.Text.Version26.fn.ib_open_pis 51505 :=
  .of_fast binary_wf (by decide +kernel)

theorem code151 : Laid false labels text 51505 ConLecheX86.Text.Version26.fn.ib_param_levels 51613 :=
  .of_fast binary_wf (by decide +kernel)

theorem code152 : Laid false labels text 51613 ConLecheX86.Text.Version26.fn.ib_params_ok 51727 :=
  .of_fast binary_wf (by decide +kernel)

theorem code153 : Laid false labels text 51727 ConLecheX86.Text.Version26.fn.ib_pi_binders 51816 :=
  .of_fast binary_wf (by decide +kernel)

theorem code154 : Laid false labels text 51816 ConLecheX86.Text.Version26.fn.ib_read_block.seg0 52725 :=
  .of_fast binary_wf (by decide +kernel)

theorem code155 : Laid false labels text 52725 ConLecheX86.Text.Version26.fn.ib_read_block.seg1 52732 :=
  .of_fast binary_wf (by decide +kernel)

theorem code156 : Laid false labels text 52732 ConLecheX86.Text.Version26.fn.ib_rec_fire 53134 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
