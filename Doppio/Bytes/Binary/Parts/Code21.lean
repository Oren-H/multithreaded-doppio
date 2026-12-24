module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version37

/-!
# A text over the bytes of its section: Code21

The parts from 415 on, before 444, of the 580 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code415 : Laid false labels text 162959 ConLecheX86.Text.Version37.fn.reduce_pin 163295 :=
  .of_fast binary_wf (by decide +kernel)

theorem code416 : Laid false labels text 163295 ConLecheX86.Text.Version37.fn.reduce_proj.seg0 164151 :=
  .of_fast binary_wf (by decide +kernel)

theorem code417 : Laid false labels text 164151 ConLecheX86.Text.Version37.fn.reduce_proj.seg1 164412 :=
  .of_fast binary_wf (by decide +kernel)

theorem code418 : Laid false labels text 164412 ConLecheX86.Text.Version37.fn.res_walk 164763 :=
  .of_fast binary_wf (by decide +kernel)

theorem code419 : Laid false labels text 164763 ConLecheX86.Text.Version37.fn.rule_body_at 164945 :=
  .of_fast binary_wf (by decide +kernel)

theorem code420 : Laid false labels text 164945 ConLecheX86.Text.Version37.fn.rule_get 165025 :=
  .of_fast binary_wf (by decide +kernel)

theorem code421 : Laid false labels text 165025 ConLecheX86.Text.Version37.fn.rule_put 165107 :=
  .of_fast binary_wf (by decide +kernel)

theorem code422 : Laid false labels text 165107 ConLecheX86.Text.Version37.fn.spine 165178 :=
  .of_fast binary_wf (by decide +kernel)

theorem code423 : Laid false labels text 165178 ConLecheX86.Text.Version37.fn.st_gen_fix 165912 :=
  .of_fast binary_wf (by decide +kernel)

theorem code424 : Laid false labels text 165912 ConLecheX86.Text.Version37.fn.st_gen_var 166498 :=
  .of_fast binary_wf (by decide +kernel)

theorem code425 : Laid false labels text 166498 ConLecheX86.Text.Version37.fn.st_intern_str 166715 :=
  .of_fast binary_wf (by decide +kernel)

theorem code426 : Laid false labels text 166715 ConLecheX86.Text.Version37.fn.st_mk_app 167398 :=
  .of_fast binary_wf (by decide +kernel)

theorem code427 : Laid false labels text 167398 ConLecheX86.Text.Version37.fn.st_mk_bignat 167573 :=
  .of_fast binary_wf (by decide +kernel)

theorem code428 : Laid false labels text 167573 ConLecheX86.Text.Version37.fn.st_mk_bvar 167761 :=
  .of_fast binary_wf (by decide +kernel)

theorem code429 : Laid false labels text 167761 ConLecheX86.Text.Version37.fn.st_mk_const 168172 :=
  .of_fast binary_wf (by decide +kernel)

theorem code430 : Laid false labels text 168172 ConLecheX86.Text.Version37.fn.st_mk_fvar 168604 :=
  .of_fast binary_wf (by decide +kernel)

theorem code431 : Laid false labels text 168604 ConLecheX86.Text.Version37.fn.st_mk_lam 169060 :=
  .of_fast binary_wf (by decide +kernel)

theorem code432 : Laid false labels text 169060 ConLecheX86.Text.Version37.fn.st_mk_let 169771 :=
  .of_fast binary_wf (by decide +kernel)

theorem code433 : Laid false labels text 169771 ConLecheX86.Text.Version37.fn.st_mk_limax 169809 :=
  .of_fast binary_wf (by decide +kernel)

theorem code434 : Laid false labels text 169809 ConLecheX86.Text.Version37.fn.st_mk_llist 170469 :=
  .of_fast binary_wf (by decide +kernel)

theorem code435 : Laid false labels text 170469 ConLecheX86.Text.Version37.fn.st_mk_lmax 170507 :=
  .of_fast binary_wf (by decide +kernel)

theorem code436 : Laid false labels text 170507 ConLecheX86.Text.Version37.fn.st_mk_lparam 170531 :=
  .of_fast binary_wf (by decide +kernel)

theorem code437 : Laid false labels text 170531 ConLecheX86.Text.Version37.fn.st_mk_lsucc 170561 :=
  .of_fast binary_wf (by decide +kernel)

theorem code438 : Laid false labels text 170561 ConLecheX86.Text.Version37.fn.st_mk_lzero 170579 :=
  .of_fast binary_wf (by decide +kernel)

theorem code439 : Laid false labels text 170579 ConLecheX86.Text.Version37.fn.st_mk_nanon 170602 :=
  .of_fast binary_wf (by decide +kernel)

theorem code440 : Laid false labels text 170602 ConLecheX86.Text.Version37.fn.st_mk_natlit 170637 :=
  .of_fast binary_wf (by decide +kernel)

theorem code441 : Laid false labels text 170637 ConLecheX86.Text.Version37.fn.st_mk_nnum 170666 :=
  .of_fast binary_wf (by decide +kernel)

theorem code442 : Laid false labels text 170666 ConLecheX86.Text.Version37.fn.st_mk_nstr 170689 :=
  .of_fast binary_wf (by decide +kernel)

theorem code443 : Laid false labels text 170689 ConLecheX86.Text.Version37.fn.st_mk_pi 171145 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
