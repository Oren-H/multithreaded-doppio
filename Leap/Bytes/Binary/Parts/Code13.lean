module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code13

The parts from 183 on, before 191, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code183 : Laid false labels text 58049 ConLecheX86.Text.Version9.fn.ib_walk_fuel 58347 :=
  .of_fast binary_wf (by decide +kernel)

theorem code184 : Laid false labels text 58347 ConLecheX86.Text.Version9.fn.ib_whnf_tele 58503 :=
  .of_fast binary_wf (by decide +kernel)

theorem code185 : Laid false labels text 58503 ConLecheX86.Text.Version9.fn.ib_with_sort 58599 :=
  .of_fast binary_wf (by decide +kernel)

theorem code186 : Laid false labels text 58599 ConLecheX86.Text.Version9.fn.infer.seg0 59424 :=
  .of_fast binary_wf (by decide +kernel)

theorem code187 : Laid false labels text 59424 ConLecheX86.Text.Version9.fn.infer.seg1 60396 :=
  .of_fast binary_wf (by decide +kernel)

theorem code188 : Laid false labels text 60396 ConLecheX86.Text.Version9.fn.infer.seg2 61304 :=
  .of_fast binary_wf (by decide +kernel)

theorem code189 : Laid false labels text 61304 ConLecheX86.Text.Version9.fn.infer.seg3 62338 :=
  .of_fast binary_wf (by decide +kernel)

theorem code190 : Laid false labels text 62338 ConLecheX86.Text.Version9.fn.infer.seg4 62707 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
