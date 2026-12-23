module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code22

The parts from 353 on, before 362, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code353 : Laid false labels text 114168 ConLecheX86.Text.Version14.fn.pr_hoist.seg1 115414 :=
  .of_fast binary_wf (by decide +kernel)

theorem code354 : Laid false labels text 115414 ConLecheX86.Text.Version14.fn.pr_hoist.seg2 115759 :=
  .of_fast binary_wf (by decide +kernel)

theorem code355 : Laid false labels text 115759 ConLecheX86.Text.Version14.fn.pr_prepare 116283 :=
  .of_fast binary_wf (by decide +kernel)

theorem code356 : Laid false labels text 116283 ConLecheX86.Text.Version14.fn.prepare_major 116486 :=
  .of_fast binary_wf (by decide +kernel)

theorem code357 : Laid false labels text 116486 ConLecheX86.Text.Version14.fn.proof_irrel 116675 :=
  .of_fast binary_wf (by decide +kernel)

theorem code358 : Laid false labels text 116675 ConLecheX86.Text.Version14.fn.prop_irrel 116772 :=
  .of_fast binary_wf (by decide +kernel)

theorem code359 : Laid false labels text 116772 ConLecheX86.Text.Version14.fn.prop_pw.seg0 117541 :=
  .of_fast binary_wf (by decide +kernel)

theorem code360 : Laid false labels text 117541 ConLecheX86.Text.Version14.fn.prop_pw.seg1 117977 :=
  .of_fast binary_wf (by decide +kernel)

theorem code361 : Laid false labels text 117977 ConLecheX86.Text.Version14.fn.ps_lines.seg0 119295 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
