module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code25

The parts from 376 on, before 397, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code376 : Laid false labels text 132590 ConLecheX86.Text.Version14.fn.ps_str.seg1 132829 :=
  .of_fast binary_wf (by decide +kernel)

theorem code377 : Laid false labels text 132829 ConLecheX86.Text.Version14.fn.pv_alls 132908 :=
  .of_fast binary_wf (by decide +kernel)

theorem code378 : Laid false labels text 132908 ConLecheX86.Text.Version14.fn.pv_ctors 133152 :=
  .of_fast binary_wf (by decide +kernel)

theorem code379 : Laid false labels text 133152 ConLecheX86.Text.Version14.fn.pv_flags 133217 :=
  .of_fast binary_wf (by decide +kernel)

theorem code380 : Laid false labels text 133217 ConLecheX86.Text.Version14.fn.pv_flat 133386 :=
  .of_fast binary_wf (by decide +kernel)

theorem code381 : Laid false labels text 133386 ConLecheX86.Text.Version14.fn.pv_names_eq 133430 :=
  .of_fast binary_wf (by decide +kernel)

theorem code382 : Laid false labels text 133430 ConLecheX86.Text.Version14.fn.pv_nparams 133470 :=
  .of_fast binary_wf (by decide +kernel)

theorem code383 : Laid false labels text 133470 ConLecheX86.Text.Version14.fn.pv_recs 133742 :=
  .of_fast binary_wf (by decide +kernel)

theorem code384 : Laid false labels text 133742 ConLecheX86.Text.Version14.fn.pv_tele 133789 :=
  .of_fast binary_wf (by decide +kernel)

theorem code385 : Laid false labels text 133789 ConLecheX86.Text.Version14.fn.pv_unsafe 133819 :=
  .of_fast binary_wf (by decide +kernel)

theorem code386 : Laid false labels text 133819 ConLecheX86.Text.Version14.fn.quick_defeq 134147 :=
  .of_fast binary_wf (by decide +kernel)

theorem code387 : Laid false labels text 134147 ConLecheX86.Text.Version14.fn.quot_form_ok 134320 :=
  .of_fast binary_wf (by decide +kernel)

theorem code388 : Laid false labels text 134320 ConLecheX86.Text.Version14.fn.quot_pin_hit 134568 :=
  .of_fast binary_wf (by decide +kernel)

theorem code389 : Laid false labels text 134568 ConLecheX86.Text.Version14.fn.quot_preds_ok 134691 :=
  .of_fast binary_wf (by decide +kernel)

theorem code390 : Laid false labels text 134691 ConLecheX86.Text.Version14.fn.rec_eta_cert 134948 :=
  .of_fast binary_wf (by decide +kernel)

theorem code391 : Laid false labels text 134948 ConLecheX86.Text.Version14.fn.rec_eta_tele 135165 :=
  .of_fast binary_wf (by decide +kernel)

theorem code392 : Laid false labels text 135165 ConLecheX86.Text.Version14.fn.reduce_nat 135554 :=
  .of_fast binary_wf (by decide +kernel)

theorem code393 : Laid false labels text 135554 ConLecheX86.Text.Version14.fn.reduce_byte 135828 :=
  .of_fast binary_wf (by decide +kernel)

theorem code394 : Laid false labels text 135828 ConLecheX86.Text.Version14.fn.reduce_pin 136164 :=
  .of_fast binary_wf (by decide +kernel)

theorem code395 : Laid false labels text 136164 ConLecheX86.Text.Version14.fn.reduce_proj.seg0 137018 :=
  .of_fast binary_wf (by decide +kernel)

theorem code396 : Laid false labels text 137018 ConLecheX86.Text.Version14.fn.reduce_proj.seg1 137232 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
