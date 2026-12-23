module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code21

The parts from 333 on, before 353, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code333 : Laid false labels text 107617 ConLecheX86.Text.Version14.fn.pin_list_ok.seg0 108533 :=
  .of_fast binary_wf (by decide +kernel)

theorem code334 : Laid false labels text 108533 ConLecheX86.Text.Version14.fn.pin_list_ok.seg1 108587 :=
  .of_fast binary_wf (by decide +kernel)

theorem code335 : Laid false labels text 108587 ConLecheX86.Text.Version14.fn.pin_matches 108618 :=
  .of_fast binary_wf (by decide +kernel)

theorem code336 : Laid false labels text 108618 ConLecheX86.Text.Version14.fn.pin_term_guard 108668 :=
  .of_fast binary_wf (by decide +kernel)

theorem code337 : Laid false labels text 108668 ConLecheX86.Text.Version14.fn.pm_get 108762 :=
  .of_fast binary_wf (by decide +kernel)

theorem code338 : Laid false labels text 108762 ConLecheX86.Text.Version14.fn.pm_put 108987 :=
  .of_fast binary_wf (by decide +kernel)

theorem code339 : Laid false labels text 108987 ConLecheX86.Text.Version14.fn.pm_get_l 109121 :=
  .of_fast binary_wf (by decide +kernel)

theorem code340 : Laid false labels text 109121 ConLecheX86.Text.Version14.fn.pn_blob 109359 :=
  .of_fast binary_wf (by decide +kernel)

theorem code341 : Laid false labels text 109359 ConLecheX86.Text.Version14.fn.pn_dump 109991 :=
  .of_fast binary_wf (by decide +kernel)

theorem code342 : Laid false labels text 109991 ConLecheX86.Text.Version14.fn.pn_entry.seg0 111125 :=
  .of_fast binary_wf (by decide +kernel)

theorem code343 : Laid false labels text 111125 ConLecheX86.Text.Version14.fn.pn_entry.seg1 111670 :=
  .of_fast binary_wf (by decide +kernel)

theorem code344 : Laid false labels text 111670 ConLecheX86.Text.Version14.fn.pn_idname 111844 :=
  .of_fast binary_wf (by decide +kernel)

theorem code345 : Laid false labels text 111844 ConLecheX86.Text.Version14.fn.pn_init 111881 :=
  .of_fast binary_wf (by decide +kernel)

theorem code346 : Laid false labels text 111881 ConLecheX86.Text.Version14.fn.pn_lit 111930 :=
  .of_fast binary_wf (by decide +kernel)

theorem code347 : Laid false labels text 111930 ConLecheX86.Text.Version14.fn.pn_op 112494 :=
  .of_fast binary_wf (by decide +kernel)

theorem code348 : Laid false labels text 112494 ConLecheX86.Text.Version14.fn.pn_ref 112666 :=
  .of_fast binary_wf (by decide +kernel)

theorem code349 : Laid false labels text 112666 ConLecheX86.Text.Version14.fn.pn_sarr 112725 :=
  .of_fast binary_wf (by decide +kernel)

theorem code350 : Laid false labels text 112725 ConLecheX86.Text.Version14.fn.pn_str 112769 :=
  .of_fast binary_wf (by decide +kernel)

theorem code351 : Laid false labels text 112769 ConLecheX86.Text.Version14.fn.pn_variant 113067 :=
  .of_fast binary_wf (by decide +kernel)

theorem code352 : Laid false labels text 113067 ConLecheX86.Text.Version14.fn.pr_hoist.seg0 114168 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
