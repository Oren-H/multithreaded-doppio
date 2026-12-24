module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version37

/-!
# A text over the bytes of its section: Code16

The parts from 328 on, before 349, of the 580 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code328 : Laid false labels text 119859 ConLecheX86.Text.Version37.fn.pa_strval 119976 :=
  .of_fast binary_wf (by decide +kernel)

theorem code329 : Laid false labels text 119976 ConLecheX86.Text.Version37.fn.pf_nat 120320 :=
  .of_fast binary_wf (by decide +kernel)

theorem code330 : Laid false labels text 120320 ConLecheX86.Text.Version37.fn.pg_ind 120490 :=
  .of_fast binary_wf (by decide +kernel)

theorem code331 : Laid false labels text 120490 ConLecheX86.Text.Version37.fn.pg_line.seg0 121749 :=
  .of_fast binary_wf (by decide +kernel)

theorem code332 : Laid false labels text 121749 ConLecheX86.Text.Version37.fn.pg_line.seg1 122915 :=
  .of_fast binary_wf (by decide +kernel)

theorem code333 : Laid false labels text 122915 ConLecheX86.Text.Version37.fn.pg_line.seg2 123886 :=
  .of_fast binary_wf (by decide +kernel)

theorem code334 : Laid false labels text 123886 ConLecheX86.Text.Version37.fn.pg_line.seg3 124114 :=
  .of_fast binary_wf (by decide +kernel)

theorem code335 : Laid false labels text 124114 ConLecheX86.Text.Version37.fn.pg_meta.seg0 124973 :=
  .of_fast binary_wf (by decide +kernel)

theorem code336 : Laid false labels text 124973 ConLecheX86.Text.Version37.fn.pg_meta.seg1 125070 :=
  .of_fast binary_wf (by decide +kernel)

theorem code337 : Laid false labels text 125070 ConLecheX86.Text.Version37.fn.pi_bool 125117 :=
  .of_fast binary_wf (by decide +kernel)

theorem code338 : Laid false labels text 125117 ConLecheX86.Text.Version37.fn.pi_desc 125177 :=
  .of_fast binary_wf (by decide +kernel)

theorem code339 : Laid false labels text 125177 ConLecheX86.Text.Version37.fn.pi_key 125496 :=
  .of_fast binary_wf (by decide +kernel)

theorem code340 : Laid false labels text 125496 ConLecheX86.Text.Version37.fn.pi_natlist 125693 :=
  .of_fast binary_wf (by decide +kernel)

theorem code341 : Laid false labels text 125693 ConLecheX86.Text.Version37.fn.pi_obj 126028 :=
  .of_fast binary_wf (by decide +kernel)

theorem code342 : Laid false labels text 126028 ConLecheX86.Text.Version37.fn.pi_objlist 126306 :=
  .of_fast binary_wf (by decide +kernel)

theorem code343 : Laid false labels text 126306 ConLecheX86.Text.Version37.fn.pi_residual 126428 :=
  .of_fast binary_wf (by decide +kernel)

theorem code344 : Laid false labels text 126428 ConLecheX86.Text.Version37.fn.pi_validate 126561 :=
  .of_fast binary_wf (by decide +kernel)

theorem code345 : Laid false labels text 126561 ConLecheX86.Text.Version37.fn.pilot_nat_add 126838 :=
  .of_fast binary_wf (by decide +kernel)

theorem code346 : Laid false labels text 126838 ConLecheX86.Text.Version37.fn.pin_cv_ok 126951 :=
  .of_fast binary_wf (by decide +kernel)

theorem code347 : Laid false labels text 126951 ConLecheX86.Text.Version37.fn.pin_eq 127560 :=
  .of_fast binary_wf (by decide +kernel)

theorem code348 : Laid false labels text 127560 ConLecheX86.Text.Version37.fn.pin_list_ok.seg0 128476 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
