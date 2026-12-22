module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code16

The parts from 217 on, before 229, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code217 : Laid false labels text 71410 ConLecheX86.Text.Version9.fn.kr_x_seen 71641 :=
  .of_fast binary_wf (by decide +kernel)

theorem code218 : Laid false labels text 71641 ConLecheX86.Text.Version9.fn.kr_x_put 71966 :=
  .of_fast binary_wf (by decide +kernel)

theorem code219 : Laid false labels text 71966 ConLecheX86.Text.Version9.fn.lazy_delta.seg0 72913 :=
  .of_fast binary_wf (by decide +kernel)

theorem code220 : Laid false labels text 72913 ConLecheX86.Text.Version9.fn.lazy_delta.seg1 73328 :=
  .of_fast binary_wf (by decide +kernel)

theorem code221 : Laid false labels text 73328 ConLecheX86.Text.Version9.fn.lazy_delta_proj 73503 :=
  .of_fast binary_wf (by decide +kernel)

theorem code222 : Laid false labels text 73503 ConLecheX86.Text.Version9.fn.lazy_delta_step 74339 :=
  .of_fast binary_wf (by decide +kernel)

theorem code223 : Laid false labels text 74339 ConLecheX86.Text.Version9.fn.leaf_guard 74880 :=
  .of_fast binary_wf (by decide +kernel)

theorem code224 : Laid false labels text 74880 ConLecheX86.Text.Version9.fn.leqv_get 74941 :=
  .of_fast binary_wf (by decide +kernel)

theorem code225 : Laid false labels text 74941 ConLecheX86.Text.Version9.fn.leqv_put 75004 :=
  .of_fast binary_wf (by decide +kernel)

theorem code226 : Laid false labels text 75004 ConLecheX86.Text.Version9.fn.lift_loose 75634 :=
  .of_fast binary_wf (by decide +kernel)

theorem code227 : Laid false labels text 75634 ConLecheX86.Text.Version9.fn.lit_major_to_ctor 75887 :=
  .of_fast binary_wf (by decide +kernel)

theorem code228 : Laid false labels text 75887 ConLecheX86.Text.Version9.fn.lit_ok 76238 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
