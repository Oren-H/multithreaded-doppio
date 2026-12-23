module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code28

The parts from 439 on, before 448, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code439 : Laid false labels text 147753 ConLecheX86.Text.Version14.fn.unfold_def.seg2 148190 :=
  .of_fast binary_wf (by decide +kernel)

theorem code440 : Laid false labels text 148190 ConLecheX86.Text.Version14.fn.unit_like_loop 148711 :=
  .of_fast binary_wf (by decide +kernel)

theorem code441 : Laid false labels text 148711 ConLecheX86.Text.Version14.fn.unres_class 149267 :=
  .of_fast binary_wf (by decide +kernel)

theorem code442 : Laid false labels text 149267 ConLecheX86.Text.Version14.fn.walk_wrap 149325 :=
  .of_fast binary_wf (by decide +kernel)

theorem code443 : Laid false labels text 149325 ConLecheX86.Text.Version14.fn.whnf 149708 :=
  .of_fast binary_wf (by decide +kernel)

theorem code444 : Laid false labels text 149708 ConLecheX86.Text.Version14.fn.whnf_core.seg0 150562 :=
  .of_fast binary_wf (by decide +kernel)

theorem code445 : Laid false labels text 150562 ConLecheX86.Text.Version14.fn.whnf_core.seg1 151466 :=
  .of_fast binary_wf (by decide +kernel)

theorem code446 : Laid false labels text 151466 ConLecheX86.Text.Version14.fn.whnf_core.seg2 152181 :=
  .of_fast binary_wf (by decide +kernel)

theorem code447 : Laid false labels text 152181 ConLecheX86.Text.Version14.fn.wm_run.seg0 153065 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
