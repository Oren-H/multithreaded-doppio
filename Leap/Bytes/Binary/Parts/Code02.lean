module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code02

The parts from 22 on, before 36, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section `text`.
Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code22 : Laid false labels text 8837 ConLecheX86.Text.Version9.fn.defeq_proj_pair 8926 :=
  .of_fast binary_wf (by decide +kernel)

theorem code23 : Laid false labels text 8926 ConLecheX86.Text.Version9.fn.defeq_spine 9115 :=
  .of_fast binary_wf (by decide +kernel)

theorem code24 : Laid false labels text 9115 ConLecheX86.Text.Version9.fn.defeq_stuck 9698 :=
  .of_fast binary_wf (by decide +kernel)

theorem code25 : Laid false labels text 9698 ConLecheX86.Text.Version9.fn.div_mod_pin 10294 :=
  .of_fast binary_wf (by decide +kernel)

theorem code26 : Laid false labels text 10294 ConLecheX86.Text.Version9.fn.dm_cert_check 10521 :=
  .of_fast binary_wf (by decide +kernel)

theorem code27 : Laid false labels text 10521 ConLecheX86.Text.Version9.fn.dm_cert_guard 10584 :=
  .of_fast binary_wf (by decide +kernel)

theorem code28 : Laid false labels text 10584 ConLecheX86.Text.Version9.fn.dm_tp_check 10681 :=
  .of_fast binary_wf (by decide +kernel)

theorem code29 : Laid false labels text 10681 ConLecheX86.Text.Version9.fn.dm_tp_guard 10812 :=
  .of_fast binary_wf (by decide +kernel)

theorem code30 : Laid false labels text 10812 ConLecheX86.Text.Version9.fn.drv_fold 11059 :=
  .of_fast binary_wf (by decide +kernel)

theorem code31 : Laid false labels text 11059 ConLecheX86.Text.Version9.fn.former_never_zero 11225 :=
  .of_fast binary_wf (by decide +kernel)

theorem code32 : Laid false labels text 11225 ConLecheX86.Text.Version9.fn.ensure_sort 11257 :=
  .of_fast binary_wf (by decide +kernel)

theorem code33 : Laid false labels text 11257 ConLecheX86.Text.Version9.fn.entry_layout.seg0 12461 :=
  .of_fast binary_wf (by decide +kernel)

theorem code34 : Laid false labels text 12461 ConLecheX86.Text.Version9.fn.entry_layout.seg1 13988 :=
  .of_fast binary_wf (by decide +kernel)

theorem code35 : Laid false labels text 13988 ConLecheX86.Text.Version9.fn.entry_layout.seg2 15221 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
