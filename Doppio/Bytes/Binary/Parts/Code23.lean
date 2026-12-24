module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version26

/-!
# A text over the bytes of its section: Code23

The parts from 407 on, before 427, of the 537 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code407 : Laid false labels text 158118 ConLecheX86.Text.Version26.fn.quot_form_ok 158291 :=
  .of_fast binary_wf (by decide +kernel)

theorem code408 : Laid false labels text 158291 ConLecheX86.Text.Version26.fn.quot_pin_hit 158539 :=
  .of_fast binary_wf (by decide +kernel)

theorem code409 : Laid false labels text 158539 ConLecheX86.Text.Version26.fn.quot_preds_ok 158662 :=
  .of_fast binary_wf (by decide +kernel)

theorem code410 : Laid false labels text 158662 ConLecheX86.Text.Version26.fn.rec_eta_cert 158919 :=
  .of_fast binary_wf (by decide +kernel)

theorem code411 : Laid false labels text 158919 ConLecheX86.Text.Version26.fn.rec_eta_tele 159141 :=
  .of_fast binary_wf (by decide +kernel)

theorem code412 : Laid false labels text 159141 ConLecheX86.Text.Version26.fn.reduce_nat 159530 :=
  .of_fast binary_wf (by decide +kernel)

theorem code413 : Laid false labels text 159530 ConLecheX86.Text.Version26.fn.reduce_byte 159804 :=
  .of_fast binary_wf (by decide +kernel)

theorem code414 : Laid false labels text 159804 ConLecheX86.Text.Version26.fn.reduce_pin 160140 :=
  .of_fast binary_wf (by decide +kernel)

theorem code415 : Laid false labels text 160140 ConLecheX86.Text.Version26.fn.reduce_proj.seg0 160996 :=
  .of_fast binary_wf (by decide +kernel)

theorem code416 : Laid false labels text 160996 ConLecheX86.Text.Version26.fn.reduce_proj.seg1 161257 :=
  .of_fast binary_wf (by decide +kernel)

theorem code417 : Laid false labels text 161257 ConLecheX86.Text.Version26.fn.res_walk 161608 :=
  .of_fast binary_wf (by decide +kernel)

theorem code418 : Laid false labels text 161608 ConLecheX86.Text.Version26.fn.rule_body_at 161790 :=
  .of_fast binary_wf (by decide +kernel)

theorem code419 : Laid false labels text 161790 ConLecheX86.Text.Version26.fn.rule_get 161870 :=
  .of_fast binary_wf (by decide +kernel)

theorem code420 : Laid false labels text 161870 ConLecheX86.Text.Version26.fn.rule_put 161952 :=
  .of_fast binary_wf (by decide +kernel)

theorem code421 : Laid false labels text 161952 ConLecheX86.Text.Version26.fn.spine 162023 :=
  .of_fast binary_wf (by decide +kernel)

theorem code422 : Laid false labels text 162023 ConLecheX86.Text.Version26.fn.st_gen_fix 162757 :=
  .of_fast binary_wf (by decide +kernel)

theorem code423 : Laid false labels text 162757 ConLecheX86.Text.Version26.fn.st_gen_var 163343 :=
  .of_fast binary_wf (by decide +kernel)

theorem code424 : Laid false labels text 163343 ConLecheX86.Text.Version26.fn.st_intern_str 163560 :=
  .of_fast binary_wf (by decide +kernel)

theorem code425 : Laid false labels text 163560 ConLecheX86.Text.Version26.fn.st_mk_app 164243 :=
  .of_fast binary_wf (by decide +kernel)

theorem code426 : Laid false labels text 164243 ConLecheX86.Text.Version26.fn.st_mk_bignat 164418 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
