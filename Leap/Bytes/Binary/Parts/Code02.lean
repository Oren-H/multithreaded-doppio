module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code02

The parts from 26 on, before 38, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section `text`.
Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code26 : Laid false labels text 10282 ConLecheX86.Text.Version14.fn.div_mod_pin 10878 :=
  .of_fast binary_wf (by decide +kernel)

theorem code27 : Laid false labels text 10878 ConLecheX86.Text.Version14.fn.dm_cert_check 11105 :=
  .of_fast binary_wf (by decide +kernel)

theorem code28 : Laid false labels text 11105 ConLecheX86.Text.Version14.fn.dm_cert_guard 11168 :=
  .of_fast binary_wf (by decide +kernel)

theorem code29 : Laid false labels text 11168 ConLecheX86.Text.Version14.fn.dm_tp_check 11265 :=
  .of_fast binary_wf (by decide +kernel)

theorem code30 : Laid false labels text 11265 ConLecheX86.Text.Version14.fn.dm_tp_guard 11396 :=
  .of_fast binary_wf (by decide +kernel)

theorem code31 : Laid false labels text 11396 ConLecheX86.Text.Version14.fn.drv_fold 11643 :=
  .of_fast binary_wf (by decide +kernel)

theorem code32 : Laid false labels text 11643 ConLecheX86.Text.Version14.fn.former_never_zero 11809 :=
  .of_fast binary_wf (by decide +kernel)

theorem code33 : Laid false labels text 11809 ConLecheX86.Text.Version14.fn.ensure_sort 11841 :=
  .of_fast binary_wf (by decide +kernel)

theorem code34 : Laid false labels text 11841 ConLecheX86.Text.Version14.fn.entry_layout.seg0 13045 :=
  .of_fast binary_wf (by decide +kernel)

theorem code35 : Laid false labels text 13045 ConLecheX86.Text.Version14.fn.entry_layout.seg1 14574 :=
  .of_fast binary_wf (by decide +kernel)

theorem code36 : Laid false labels text 14574 ConLecheX86.Text.Version14.fn.entry_layout.seg2 15805 :=
  .of_fast binary_wf (by decide +kernel)

theorem code37 : Laid false labels text 15805 ConLecheX86.Text.Version14.fn.entry_layout.seg3 17136 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
