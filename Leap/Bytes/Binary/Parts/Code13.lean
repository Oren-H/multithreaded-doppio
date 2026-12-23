module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code13

The parts from 198 on, before 205, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code198 : Laid false labels text 66194 ConLecheX86.Text.Version14.fn.inst_rev 66811 :=
  .of_fast binary_wf (by decide +kernel)

theorem code199 : Laid false labels text 66811 ConLecheX86.Text.Version14.fn.inst_rev_m.seg0 67717 :=
  .of_fast binary_wf (by decide +kernel)

theorem code200 : Laid false labels text 67717 ConLecheX86.Text.Version14.fn.inst_rev_m.seg1 68616 :=
  .of_fast binary_wf (by decide +kernel)

theorem code201 : Laid false labels text 68616 ConLecheX86.Text.Version14.fn.inst_rev_m.seg2 69598 :=
  .of_fast binary_wf (by decide +kernel)

theorem code202 : Laid false labels text 69598 ConLecheX86.Text.Version14.fn.inst_rev_m.seg3 70494 :=
  .of_fast binary_wf (by decide +kernel)

theorem code203 : Laid false labels text 70494 ConLecheX86.Text.Version14.fn.inst_rev_m.seg4 71220 :=
  .of_fast binary_wf (by decide +kernel)

theorem code204 : Laid false labels text 71220 ConLecheX86.Text.Version14.fn.inst_lr.seg0 72238 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
