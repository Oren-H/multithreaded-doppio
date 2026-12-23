module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code26

The parts from 397 on, before 424, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code397 : Laid false labels text 137232 ConLecheX86.Text.Version14.fn.res_walk 137634 :=
  .of_fast binary_wf (by decide +kernel)

theorem code398 : Laid false labels text 137634 ConLecheX86.Text.Version14.fn.rule_body_at 137816 :=
  .of_fast binary_wf (by decide +kernel)

theorem code399 : Laid false labels text 137816 ConLecheX86.Text.Version14.fn.rule_get 137896 :=
  .of_fast binary_wf (by decide +kernel)

theorem code400 : Laid false labels text 137896 ConLecheX86.Text.Version14.fn.rule_put 137978 :=
  .of_fast binary_wf (by decide +kernel)

theorem code401 : Laid false labels text 137978 ConLecheX86.Text.Version14.fn.spine 138049 :=
  .of_fast binary_wf (by decide +kernel)

theorem code402 : Laid false labels text 138049 ConLecheX86.Text.Version14.fn.st_gen_fix 138544 :=
  .of_fast binary_wf (by decide +kernel)

theorem code403 : Laid false labels text 138544 ConLecheX86.Text.Version14.fn.st_gen_var 138807 :=
  .of_fast binary_wf (by decide +kernel)

theorem code404 : Laid false labels text 138807 ConLecheX86.Text.Version14.fn.st_intern_str 138964 :=
  .of_fast binary_wf (by decide +kernel)

theorem code405 : Laid false labels text 138964 ConLecheX86.Text.Version14.fn.st_mk_app 139485 :=
  .of_fast binary_wf (by decide +kernel)

theorem code406 : Laid false labels text 139485 ConLecheX86.Text.Version14.fn.st_mk_bignat 139651 :=
  .of_fast binary_wf (by decide +kernel)

theorem code407 : Laid false labels text 139651 ConLecheX86.Text.Version14.fn.st_mk_bvar 139775 :=
  .of_fast binary_wf (by decide +kernel)

theorem code408 : Laid false labels text 139775 ConLecheX86.Text.Version14.fn.st_mk_const 140069 :=
  .of_fast binary_wf (by decide +kernel)

theorem code409 : Laid false labels text 140069 ConLecheX86.Text.Version14.fn.st_mk_fvar 140382 :=
  .of_fast binary_wf (by decide +kernel)

theorem code410 : Laid false labels text 140382 ConLecheX86.Text.Version14.fn.st_mk_lam 140766 :=
  .of_fast binary_wf (by decide +kernel)

theorem code411 : Laid false labels text 140766 ConLecheX86.Text.Version14.fn.st_mk_let 141357 :=
  .of_fast binary_wf (by decide +kernel)

theorem code412 : Laid false labels text 141357 ConLecheX86.Text.Version14.fn.st_mk_limax 141395 :=
  .of_fast binary_wf (by decide +kernel)

theorem code413 : Laid false labels text 141395 ConLecheX86.Text.Version14.fn.st_mk_llist 141866 :=
  .of_fast binary_wf (by decide +kernel)

theorem code414 : Laid false labels text 141866 ConLecheX86.Text.Version14.fn.st_mk_lmax 141904 :=
  .of_fast binary_wf (by decide +kernel)

theorem code415 : Laid false labels text 141904 ConLecheX86.Text.Version14.fn.st_mk_lparam 141928 :=
  .of_fast binary_wf (by decide +kernel)

theorem code416 : Laid false labels text 141928 ConLecheX86.Text.Version14.fn.st_mk_lsucc 141958 :=
  .of_fast binary_wf (by decide +kernel)

theorem code417 : Laid false labels text 141958 ConLecheX86.Text.Version14.fn.st_mk_lzero 141976 :=
  .of_fast binary_wf (by decide +kernel)

theorem code418 : Laid false labels text 141976 ConLecheX86.Text.Version14.fn.st_mk_nanon 141999 :=
  .of_fast binary_wf (by decide +kernel)

theorem code419 : Laid false labels text 141999 ConLecheX86.Text.Version14.fn.st_mk_natlit 142034 :=
  .of_fast binary_wf (by decide +kernel)

theorem code420 : Laid false labels text 142034 ConLecheX86.Text.Version14.fn.st_mk_nnum 142063 :=
  .of_fast binary_wf (by decide +kernel)

theorem code421 : Laid false labels text 142063 ConLecheX86.Text.Version14.fn.st_mk_nstr 142086 :=
  .of_fast binary_wf (by decide +kernel)

theorem code422 : Laid false labels text 142086 ConLecheX86.Text.Version14.fn.st_mk_pi 142470 :=
  .of_fast binary_wf (by decide +kernel)

theorem code423 : Laid false labels text 142470 ConLecheX86.Text.Version14.fn.st_mk_proj 142797 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
