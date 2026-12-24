module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version37

/-!
# A text over the bytes of its section: Code08

The parts from 176 on, before 193, of the 580 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code176 : Laid false labels text 59284 ConLecheX86.Text.Version37.fn.ib_struct_used_later 59327 :=
  .of_fast binary_wf (by decide +kernel)

theorem code177 : Laid false labels text 59327 ConLecheX86.Text.Version37.fn.ib_target_abs 60025 :=
  .of_fast binary_wf (by decide +kernel)

theorem code178 : Laid false labels text 60025 ConLecheX86.Text.Version37.fn.ib_target_class_match 60195 :=
  .of_fast binary_wf (by decide +kernel)

theorem code179 : Laid false labels text 60195 ConLecheX86.Text.Version37.fn.ib_target_k53 60969 :=
  .of_fast binary_wf (by decide +kernel)

theorem code180 : Laid false labels text 60969 ConLecheX86.Text.Version37.fn.ib_target_major_nfs 61141 :=
  .of_fast binary_wf (by decide +kernel)

theorem code181 : Laid false labels text 61141 ConLecheX86.Text.Version37.fn.ib_target_major_of 61792 :=
  .of_fast binary_wf (by decide +kernel)

theorem code182 : Laid false labels text 61792 ConLecheX86.Text.Version37.fn.ib_target_outside_inst 61984 :=
  .of_fast binary_wf (by decide +kernel)

theorem code183 : Laid false labels text 61984 ConLecheX86.Text.Version37.fn.ib_target_params_defeq 62374 :=
  .of_fast binary_wf (by decide +kernel)

theorem code184 : Laid false labels text 62374 ConLecheX86.Text.Version37.fn.ib_target_pi_doms_with 62518 :=
  .of_fast binary_wf (by decide +kernel)

theorem code185 : Laid false labels text 62518 ConLecheX86.Text.Version37.fn.ib_target_pins.seg0 63511 :=
  .of_fast binary_wf (by decide +kernel)

theorem code186 : Laid false labels text 63511 ConLecheX86.Text.Version37.fn.ib_target_pins.seg1 63788 :=
  .of_fast binary_wf (by decide +kernel)

theorem code187 : Laid false labels text 63788 ConLecheX86.Text.Version37.fn.ib_walk_fuel 64276 :=
  .of_fast binary_wf (by decide +kernel)

theorem code188 : Laid false labels text 64276 ConLecheX86.Text.Version37.fn.ib_whnf_tele 64432 :=
  .of_fast binary_wf (by decide +kernel)

theorem code189 : Laid false labels text 64432 ConLecheX86.Text.Version37.fn.ib_with_sort 64528 :=
  .of_fast binary_wf (by decide +kernel)

theorem code190 : Laid false labels text 64528 ConLecheX86.Text.Version37.fn.infer.seg0 65389 :=
  .of_fast binary_wf (by decide +kernel)

theorem code191 : Laid false labels text 65389 ConLecheX86.Text.Version37.fn.infer.seg1 66332 :=
  .of_fast binary_wf (by decide +kernel)

theorem code192 : Laid false labels text 66332 ConLecheX86.Text.Version37.fn.infer.seg2 67265 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
