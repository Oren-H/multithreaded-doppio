module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version26

/-!
# A text over the bytes of its section: Code09

The parts from 180 on, before 194, of the 537 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code180 : Laid false labels text 58887 ConLecheX86.Text.Version26.fn.ib_target_major_nfs 59059 :=
  .of_fast binary_wf (by decide +kernel)

theorem code181 : Laid false labels text 59059 ConLecheX86.Text.Version26.fn.ib_target_major_of 59710 :=
  .of_fast binary_wf (by decide +kernel)

theorem code182 : Laid false labels text 59710 ConLecheX86.Text.Version26.fn.ib_target_outside_inst 59902 :=
  .of_fast binary_wf (by decide +kernel)

theorem code183 : Laid false labels text 59902 ConLecheX86.Text.Version26.fn.ib_target_params_defeq 60292 :=
  .of_fast binary_wf (by decide +kernel)

theorem code184 : Laid false labels text 60292 ConLecheX86.Text.Version26.fn.ib_target_pi_doms_with 60436 :=
  .of_fast binary_wf (by decide +kernel)

theorem code185 : Laid false labels text 60436 ConLecheX86.Text.Version26.fn.ib_target_pins.seg0 61429 :=
  .of_fast binary_wf (by decide +kernel)

theorem code186 : Laid false labels text 61429 ConLecheX86.Text.Version26.fn.ib_target_pins.seg1 61706 :=
  .of_fast binary_wf (by decide +kernel)

theorem code187 : Laid false labels text 61706 ConLecheX86.Text.Version26.fn.ib_walk_fuel 62004 :=
  .of_fast binary_wf (by decide +kernel)

theorem code188 : Laid false labels text 62004 ConLecheX86.Text.Version26.fn.ib_whnf_tele 62160 :=
  .of_fast binary_wf (by decide +kernel)

theorem code189 : Laid false labels text 62160 ConLecheX86.Text.Version26.fn.ib_with_sort 62256 :=
  .of_fast binary_wf (by decide +kernel)

theorem code190 : Laid false labels text 62256 ConLecheX86.Text.Version26.fn.infer.seg0 63090 :=
  .of_fast binary_wf (by decide +kernel)

theorem code191 : Laid false labels text 63090 ConLecheX86.Text.Version26.fn.infer.seg1 64040 :=
  .of_fast binary_wf (by decide +kernel)

theorem code192 : Laid false labels text 64040 ConLecheX86.Text.Version26.fn.infer.seg2 64970 :=
  .of_fast binary_wf (by decide +kernel)

theorem code193 : Laid false labels text 64970 ConLecheX86.Text.Version26.fn.infer.seg3 65916 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
