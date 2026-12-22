module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code12

The parts from 170 on, before 183, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code170 : Laid false labels text 53316 ConLecheX86.Text.Version9.fn.ib_struct_ctor_resid 53498 :=
  .of_fast binary_wf (by decide +kernel)

theorem code171 : Laid false labels text 53498 ConLecheX86.Text.Version9.fn.ib_struct_proj_bodies 53749 :=
  .of_fast binary_wf (by decide +kernel)

theorem code172 : Laid false labels text 53749 ConLecheX86.Text.Version9.fn.ib_struct_used_later 53792 :=
  .of_fast binary_wf (by decide +kernel)

theorem code173 : Laid false labels text 53792 ConLecheX86.Text.Version9.fn.ib_target_abs 54286 :=
  .of_fast binary_wf (by decide +kernel)

theorem code174 : Laid false labels text 54286 ConLecheX86.Text.Version9.fn.ib_target_class_match 54456 :=
  .of_fast binary_wf (by decide +kernel)

theorem code175 : Laid false labels text 54456 ConLecheX86.Text.Version9.fn.ib_target_k53 55230 :=
  .of_fast binary_wf (by decide +kernel)

theorem code176 : Laid false labels text 55230 ConLecheX86.Text.Version9.fn.ib_target_major_nfs 55402 :=
  .of_fast binary_wf (by decide +kernel)

theorem code177 : Laid false labels text 55402 ConLecheX86.Text.Version9.fn.ib_target_major_of 56053 :=
  .of_fast binary_wf (by decide +kernel)

theorem code178 : Laid false labels text 56053 ConLecheX86.Text.Version9.fn.ib_target_outside_inst 56245 :=
  .of_fast binary_wf (by decide +kernel)

theorem code179 : Laid false labels text 56245 ConLecheX86.Text.Version9.fn.ib_target_params_defeq 56635 :=
  .of_fast binary_wf (by decide +kernel)

theorem code180 : Laid false labels text 56635 ConLecheX86.Text.Version9.fn.ib_target_pi_doms_with 56779 :=
  .of_fast binary_wf (by decide +kernel)

theorem code181 : Laid false labels text 56779 ConLecheX86.Text.Version9.fn.ib_target_pins.seg0 57772 :=
  .of_fast binary_wf (by decide +kernel)

theorem code182 : Laid false labels text 57772 ConLecheX86.Text.Version9.fn.ib_target_pins.seg1 58049 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
