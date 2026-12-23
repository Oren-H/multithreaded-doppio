module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code20

The parts from 315 on, before 333, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code315 : Laid false labels text 102988 ConLecheX86.Text.Version14.fn.rn_front 103287 :=
  .of_fast binary_wf (by decide +kernel)

theorem code316 : Laid false labels text 103287 ConLecheX86.Text.Version14.fn.rn_parse 103453 :=
  .of_fast binary_wf (by decide +kernel)

theorem code317 : Laid false labels text 103453 ConLecheX86.Text.Version14.fn.rn_line 103898 :=
  .of_fast binary_wf (by decide +kernel)

theorem code318 : Laid false labels text 103898 ConLecheX86.Text.Version14.fn.rn_ids 103966 :=
  .of_fast binary_wf (by decide +kernel)

theorem code319 : Laid false labels text 103966 ConLecheX86.Text.Version14.fn.rn_ind 104384 :=
  .of_fast binary_wf (by decide +kernel)

theorem code320 : Laid false labels text 104384 ConLecheX86.Text.Version14.fn.pg_meta.seg0 105243 :=
  .of_fast binary_wf (by decide +kernel)

theorem code321 : Laid false labels text 105243 ConLecheX86.Text.Version14.fn.pg_meta.seg1 105340 :=
  .of_fast binary_wf (by decide +kernel)

theorem code322 : Laid false labels text 105340 ConLecheX86.Text.Version14.fn.pi_bool 105387 :=
  .of_fast binary_wf (by decide +kernel)

theorem code323 : Laid false labels text 105387 ConLecheX86.Text.Version14.fn.pi_desc 105447 :=
  .of_fast binary_wf (by decide +kernel)

theorem code324 : Laid false labels text 105447 ConLecheX86.Text.Version14.fn.pi_key 105766 :=
  .of_fast binary_wf (by decide +kernel)

theorem code325 : Laid false labels text 105766 ConLecheX86.Text.Version14.fn.pi_natlist 105956 :=
  .of_fast binary_wf (by decide +kernel)

theorem code326 : Laid false labels text 105956 ConLecheX86.Text.Version14.fn.pi_obj 106272 :=
  .of_fast binary_wf (by decide +kernel)

theorem code327 : Laid false labels text 106272 ConLecheX86.Text.Version14.fn.pi_objlist 106550 :=
  .of_fast binary_wf (by decide +kernel)

theorem code328 : Laid false labels text 106550 ConLecheX86.Text.Version14.fn.pi_residual 106672 :=
  .of_fast binary_wf (by decide +kernel)

theorem code329 : Laid false labels text 106672 ConLecheX86.Text.Version14.fn.pi_validate 106805 :=
  .of_fast binary_wf (by decide +kernel)

theorem code330 : Laid false labels text 106805 ConLecheX86.Text.Version14.fn.pilot_nat_add 106906 :=
  .of_fast binary_wf (by decide +kernel)

theorem code331 : Laid false labels text 106906 ConLecheX86.Text.Version14.fn.pin_cv_ok 107019 :=
  .of_fast binary_wf (by decide +kernel)

theorem code332 : Laid false labels text 107019 ConLecheX86.Text.Version14.fn.pin_eq 107617 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
