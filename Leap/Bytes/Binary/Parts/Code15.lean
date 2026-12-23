module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code15

The parts from 224 on, before 235, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code224 : Laid false labels text 76785 ConLecheX86.Text.Version14.fn.kr_x_get 76970 :=
  .of_fast binary_wf (by decide +kernel)

theorem code225 : Laid false labels text 76970 ConLecheX86.Text.Version14.fn.kr_x_seen 77452 :=
  .of_fast binary_wf (by decide +kernel)

theorem code226 : Laid false labels text 77452 ConLecheX86.Text.Version14.fn.kr_x_put 77777 :=
  .of_fast binary_wf (by decide +kernel)

theorem code227 : Laid false labels text 77777 ConLecheX86.Text.Version14.fn.lazy_delta.seg0 78761 :=
  .of_fast binary_wf (by decide +kernel)

theorem code228 : Laid false labels text 78761 ConLecheX86.Text.Version14.fn.lazy_delta.seg1 79755 :=
  .of_fast binary_wf (by decide +kernel)

theorem code229 : Laid false labels text 79755 ConLecheX86.Text.Version14.fn.lazy_delta_proj 79930 :=
  .of_fast binary_wf (by decide +kernel)

theorem code230 : Laid false labels text 79930 ConLecheX86.Text.Version14.fn.lazy_delta_step.seg0 80856 :=
  .of_fast binary_wf (by decide +kernel)

theorem code231 : Laid false labels text 80856 ConLecheX86.Text.Version14.fn.lazy_delta_step.seg1 80900 :=
  .of_fast binary_wf (by decide +kernel)

theorem code232 : Laid false labels text 80900 ConLecheX86.Text.Version14.fn.proj_field 81617 :=
  .of_fast binary_wf (by decide +kernel)

theorem code233 : Laid false labels text 81617 ConLecheX86.Text.Version14.fn.leaf_guard 82169 :=
  .of_fast binary_wf (by decide +kernel)

theorem code234 : Laid false labels text 82169 ConLecheX86.Text.Version14.fn.leqv_get 82230 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
