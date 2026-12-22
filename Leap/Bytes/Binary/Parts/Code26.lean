module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code26

The parts from 369 on, before 386, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code369 : Laid false labels text 118362 ConLecheX86.Text.Version9.fn.quick_defeq 118533 :=
  .of_fast binary_wf (by decide +kernel)

theorem code370 : Laid false labels text 118533 ConLecheX86.Text.Version9.fn.quot_form_ok 118706 :=
  .of_fast binary_wf (by decide +kernel)

theorem code371 : Laid false labels text 118706 ConLecheX86.Text.Version9.fn.quot_pin_hit 118954 :=
  .of_fast binary_wf (by decide +kernel)

theorem code372 : Laid false labels text 118954 ConLecheX86.Text.Version9.fn.quot_preds_ok 119077 :=
  .of_fast binary_wf (by decide +kernel)

theorem code373 : Laid false labels text 119077 ConLecheX86.Text.Version9.fn.rec_eta_cert 119334 :=
  .of_fast binary_wf (by decide +kernel)

theorem code374 : Laid false labels text 119334 ConLecheX86.Text.Version9.fn.rec_eta_tele 119551 :=
  .of_fast binary_wf (by decide +kernel)

theorem code375 : Laid false labels text 119551 ConLecheX86.Text.Version9.fn.reduce_nat 119912 :=
  .of_fast binary_wf (by decide +kernel)

theorem code376 : Laid false labels text 119912 ConLecheX86.Text.Version9.fn.reduce_byte 120186 :=
  .of_fast binary_wf (by decide +kernel)

theorem code377 : Laid false labels text 120186 ConLecheX86.Text.Version9.fn.reduce_pin 120522 :=
  .of_fast binary_wf (by decide +kernel)

theorem code378 : Laid false labels text 120522 ConLecheX86.Text.Version9.fn.reduce_proj.seg0 121378 :=
  .of_fast binary_wf (by decide +kernel)

theorem code379 : Laid false labels text 121378 ConLecheX86.Text.Version9.fn.reduce_proj.seg1 121506 :=
  .of_fast binary_wf (by decide +kernel)

theorem code380 : Laid false labels text 121506 ConLecheX86.Text.Version9.fn.res_walk 121908 :=
  .of_fast binary_wf (by decide +kernel)

theorem code381 : Laid false labels text 121908 ConLecheX86.Text.Version9.fn.rule_body_at 122090 :=
  .of_fast binary_wf (by decide +kernel)

theorem code382 : Laid false labels text 122090 ConLecheX86.Text.Version9.fn.rule_get 122170 :=
  .of_fast binary_wf (by decide +kernel)

theorem code383 : Laid false labels text 122170 ConLecheX86.Text.Version9.fn.rule_put 122252 :=
  .of_fast binary_wf (by decide +kernel)

theorem code384 : Laid false labels text 122252 ConLecheX86.Text.Version9.fn.spine 122323 :=
  .of_fast binary_wf (by decide +kernel)

theorem code385 : Laid false labels text 122323 ConLecheX86.Text.Version9.fn.st_gen_fix 122818 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
