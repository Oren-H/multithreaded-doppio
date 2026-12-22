module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code29

The parts from 424 on, before 433, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code424 : Laid false labels text 132162 ConLecheX86.Text.Version9.fn.walk_wrap 132220 :=
  .of_fast binary_wf (by decide +kernel)

theorem code425 : Laid false labels text 132220 ConLecheX86.Text.Version9.fn.whnf 132490 :=
  .of_fast binary_wf (by decide +kernel)

theorem code426 : Laid false labels text 132490 ConLecheX86.Text.Version9.fn.whnf_core.seg0 133344 :=
  .of_fast binary_wf (by decide +kernel)

theorem code427 : Laid false labels text 133344 ConLecheX86.Text.Version9.fn.whnf_core.seg1 134248 :=
  .of_fast binary_wf (by decide +kernel)

theorem code428 : Laid false labels text 134248 ConLecheX86.Text.Version9.fn.whnf_core.seg2 134963 :=
  .of_fast binary_wf (by decide +kernel)

theorem code429 : Laid false labels text 134963 ConLecheX86.Text.Version9.fn.wscoped 135357 :=
  .of_fast binary_wf (by decide +kernel)

theorem code430 : Laid false labels text 135357 ConLecheX86.Text.Version9.fn.cap_bvar_sweep 135404 :=
  .of_fast binary_wf (by decide +kernel)

theorem code431 : Laid false labels text 135404 ConLecheX86.Text.Version9.fn.cap_flush 135530 :=
  .of_fast binary_wf (by decide +kernel)

theorem code432 : Laid false labels text 135530 ConLecheX86.Text.Version9.fn.cap_promote.seg0 136221 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
