module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code01

The parts from 13 on, before 26, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section `text`.
Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code13 : Laid false labels text 5403 ConLecheX86.Text.Version14.fn.decl_arms.seg0 6185 :=
  .of_fast binary_wf (by decide +kernel)

theorem code14 : Laid false labels text 6185 ConLecheX86.Text.Version14.fn.decl_arms.seg1 6429 :=
  .of_fast binary_wf (by decide +kernel)

theorem code15 : Laid false labels text 6429 ConLecheX86.Text.Version14.fn.decl_kind 6504 :=
  .of_fast binary_wf (by decide +kernel)

theorem code16 : Laid false labels text 6504 ConLecheX86.Text.Version14.fn.decl_step 6564 :=
  .of_fast binary_wf (by decide +kernel)

theorem code17 : Laid false labels text 6564 ConLecheX86.Text.Version14.fn.defeq.seg0 7357 :=
  .of_fast binary_wf (by decide +kernel)

theorem code18 : Laid false labels text 7357 ConLecheX86.Text.Version14.fn.defeq.seg1 8284 :=
  .of_fast binary_wf (by decide +kernel)

theorem code19 : Laid false labels text 8284 ConLecheX86.Text.Version14.fn.defeq.seg2 8408 :=
  .of_fast binary_wf (by decide +kernel)

theorem code20 : Laid false labels text 8408 ConLecheX86.Text.Version14.fn.defeq_binders 8927 :=
  .of_fast binary_wf (by decide +kernel)

theorem code21 : Laid false labels text 8927 ConLecheX86.Text.Version14.fn.defeq_list 9036 :=
  .of_fast binary_wf (by decide +kernel)

theorem code22 : Laid false labels text 9036 ConLecheX86.Text.Version14.fn.defeq_offset 9428 :=
  .of_fast binary_wf (by decide +kernel)

theorem code23 : Laid false labels text 9428 ConLecheX86.Text.Version14.fn.defeq_proj_pair 9517 :=
  .of_fast binary_wf (by decide +kernel)

theorem code24 : Laid false labels text 9517 ConLecheX86.Text.Version14.fn.defeq_spine 9706 :=
  .of_fast binary_wf (by decide +kernel)

theorem code25 : Laid false labels text 9706 ConLecheX86.Text.Version14.fn.defeq_stuck 10282 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
