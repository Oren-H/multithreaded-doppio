module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version29

/-!
# A text over the bytes of its section: Code18

The parts from 333 on, before 356, of the 545 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code333 : Laid false labels text 120731 ConLecheX86.Text.Version29.fn.pg_line.seg3 120959 :=
  .of_fast binary_wf (by decide +kernel)

theorem code334 : Laid false labels text 120959 ConLecheX86.Text.Version29.fn.pg_meta.seg0 121818 :=
  .of_fast binary_wf (by decide +kernel)

theorem code335 : Laid false labels text 121818 ConLecheX86.Text.Version29.fn.pg_meta.seg1 121915 :=
  .of_fast binary_wf (by decide +kernel)

theorem code336 : Laid false labels text 121915 ConLecheX86.Text.Version29.fn.pi_bool 121962 :=
  .of_fast binary_wf (by decide +kernel)

theorem code337 : Laid false labels text 121962 ConLecheX86.Text.Version29.fn.pi_desc 122022 :=
  .of_fast binary_wf (by decide +kernel)

theorem code338 : Laid false labels text 122022 ConLecheX86.Text.Version29.fn.pi_key 122341 :=
  .of_fast binary_wf (by decide +kernel)

theorem code339 : Laid false labels text 122341 ConLecheX86.Text.Version29.fn.pi_natlist 122538 :=
  .of_fast binary_wf (by decide +kernel)

theorem code340 : Laid false labels text 122538 ConLecheX86.Text.Version29.fn.pi_obj 122873 :=
  .of_fast binary_wf (by decide +kernel)

theorem code341 : Laid false labels text 122873 ConLecheX86.Text.Version29.fn.pi_objlist 123151 :=
  .of_fast binary_wf (by decide +kernel)

theorem code342 : Laid false labels text 123151 ConLecheX86.Text.Version29.fn.pi_residual 123273 :=
  .of_fast binary_wf (by decide +kernel)

theorem code343 : Laid false labels text 123273 ConLecheX86.Text.Version29.fn.pi_validate 123406 :=
  .of_fast binary_wf (by decide +kernel)

theorem code344 : Laid false labels text 123406 ConLecheX86.Text.Version29.fn.pilot_nat_add 123683 :=
  .of_fast binary_wf (by decide +kernel)

theorem code345 : Laid false labels text 123683 ConLecheX86.Text.Version29.fn.pin_cv_ok 123796 :=
  .of_fast binary_wf (by decide +kernel)

theorem code346 : Laid false labels text 123796 ConLecheX86.Text.Version29.fn.pin_eq 124405 :=
  .of_fast binary_wf (by decide +kernel)

theorem code347 : Laid false labels text 124405 ConLecheX86.Text.Version29.fn.pin_list_ok.seg0 125321 :=
  .of_fast binary_wf (by decide +kernel)

theorem code348 : Laid false labels text 125321 ConLecheX86.Text.Version29.fn.pin_list_ok.seg1 125375 :=
  .of_fast binary_wf (by decide +kernel)

theorem code349 : Laid false labels text 125375 ConLecheX86.Text.Version29.fn.pin_matches 125406 :=
  .of_fast binary_wf (by decide +kernel)

theorem code350 : Laid false labels text 125406 ConLecheX86.Text.Version29.fn.pin_term_guard 125456 :=
  .of_fast binary_wf (by decide +kernel)

theorem code351 : Laid false labels text 125456 ConLecheX86.Text.Version29.fn.pm_get 125565 :=
  .of_fast binary_wf (by decide +kernel)

theorem code352 : Laid false labels text 125565 ConLecheX86.Text.Version29.fn.pm_put 125792 :=
  .of_fast binary_wf (by decide +kernel)

theorem code353 : Laid false labels text 125792 ConLecheX86.Text.Version29.fn.pm_far 126127 :=
  .of_fast binary_wf (by decide +kernel)

theorem code354 : Laid false labels text 126127 ConLecheX86.Text.Version29.fn.pm_get_l 126280 :=
  .of_fast binary_wf (by decide +kernel)

theorem code355 : Laid false labels text 126280 ConLecheX86.Text.Version29.fn.pn_blob 127184 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
