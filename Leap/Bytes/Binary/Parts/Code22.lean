module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code22

The parts from 317 on, before 332, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code317 : Laid false labels text 98788 ConLecheX86.Text.Version9.fn.pi_residual 98910 :=
  .of_fast binary_wf (by decide +kernel)

theorem code318 : Laid false labels text 98910 ConLecheX86.Text.Version9.fn.pi_validate 99043 :=
  .of_fast binary_wf (by decide +kernel)

theorem code319 : Laid false labels text 99043 ConLecheX86.Text.Version9.fn.pilot_nat_add 99144 :=
  .of_fast binary_wf (by decide +kernel)

theorem code320 : Laid false labels text 99144 ConLecheX86.Text.Version9.fn.pin_cv_ok 99257 :=
  .of_fast binary_wf (by decide +kernel)

theorem code321 : Laid false labels text 99257 ConLecheX86.Text.Version9.fn.pin_eq 99855 :=
  .of_fast binary_wf (by decide +kernel)

theorem code322 : Laid false labels text 99855 ConLecheX86.Text.Version9.fn.pin_list_ok.seg0 100771 :=
  .of_fast binary_wf (by decide +kernel)

theorem code323 : Laid false labels text 100771 ConLecheX86.Text.Version9.fn.pin_list_ok.seg1 100825 :=
  .of_fast binary_wf (by decide +kernel)

theorem code324 : Laid false labels text 100825 ConLecheX86.Text.Version9.fn.pin_matches 100856 :=
  .of_fast binary_wf (by decide +kernel)

theorem code325 : Laid false labels text 100856 ConLecheX86.Text.Version9.fn.pin_term_guard 100906 :=
  .of_fast binary_wf (by decide +kernel)

theorem code326 : Laid false labels text 100906 ConLecheX86.Text.Version9.fn.pm_get 100994 :=
  .of_fast binary_wf (by decide +kernel)

theorem code327 : Laid false labels text 100994 ConLecheX86.Text.Version9.fn.pm_put 101222 :=
  .of_fast binary_wf (by decide +kernel)

theorem code328 : Laid false labels text 101222 ConLecheX86.Text.Version9.fn.pm_get_l 101354 :=
  .of_fast binary_wf (by decide +kernel)

theorem code329 : Laid false labels text 101354 ConLecheX86.Text.Version9.fn.pn_blob 101592 :=
  .of_fast binary_wf (by decide +kernel)

theorem code330 : Laid false labels text 101592 ConLecheX86.Text.Version9.fn.pn_dump 102224 :=
  .of_fast binary_wf (by decide +kernel)

theorem code331 : Laid false labels text 102224 ConLecheX86.Text.Version9.fn.pn_entry.seg0 103358 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
