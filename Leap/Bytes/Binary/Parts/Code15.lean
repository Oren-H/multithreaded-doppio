module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code15

The parts from 198 on, before 217, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code198 : Laid false labels text 67684 ConLecheX86.Text.Version9.fn.inst_rev_m.seg3 68040 :=
  .of_fast binary_wf (by decide +kernel)

theorem code199 : Laid false labels text 68040 ConLecheX86.Text.Version9.fn.inst_spine 68131 :=
  .of_fast binary_wf (by decide +kernel)

theorem code200 : Laid false labels text 68131 ConLecheX86.Text.Version9.fn.iota_case_at 68219 :=
  .of_fast binary_wf (by decide +kernel)

theorem code201 : Laid false labels text 68219 ConLecheX86.Text.Version9.fn.iota_certs_full 68430 :=
  .of_fast binary_wf (by decide +kernel)

theorem code202 : Laid false labels text 68430 ConLecheX86.Text.Version9.fn.iota_index_ok 68659 :=
  .of_fast binary_wf (by decide +kernel)

theorem code203 : Laid false labels text 68659 ConLecheX86.Text.Version9.fn.iota_rec.seg0 69641 :=
  .of_fast binary_wf (by decide +kernel)

theorem code204 : Laid false labels text 69641 ConLecheX86.Text.Version9.fn.iota_rec.seg1 70090 :=
  .of_fast binary_wf (by decide +kernel)

theorem code205 : Laid false labels text 70090 ConLecheX86.Text.Version9.fn.iota_rec_at 70295 :=
  .of_fast binary_wf (by decide +kernel)

theorem code206 : Laid false labels text 70295 ConLecheX86.Text.Version9.fn.is_prop_type 70371 :=
  .of_fast binary_wf (by decide +kernel)

theorem code207 : Laid false labels text 70371 ConLecheX86.Text.Version9.fn.kr_ctty_get 70377 :=
  .of_fast binary_wf (by decide +kernel)

theorem code208 : Laid false labels text 70377 ConLecheX86.Text.Version9.fn.kr_ctty_put 70426 :=
  .of_fast binary_wf (by decide +kernel)

theorem code209 : Laid false labels text 70426 ConLecheX86.Text.Version9.fn.kr_ctval_get 70432 :=
  .of_fast binary_wf (by decide +kernel)

theorem code210 : Laid false labels text 70432 ConLecheX86.Text.Version9.fn.kr_ctval_put 70481 :=
  .of_fast binary_wf (by decide +kernel)

theorem code211 : Laid false labels text 70481 ConLecheX86.Text.Version9.fn.kr_fresh 70519 :=
  .of_fast binary_wf (by decide +kernel)

theorem code212 : Laid false labels text 70519 ConLecheX86.Text.Version9.fn.kr_type_get 70658 :=
  .of_fast binary_wf (by decide +kernel)

theorem code213 : Laid false labels text 70658 ConLecheX86.Text.Version9.fn.kr_type_put 70871 :=
  .of_fast binary_wf (by decide +kernel)

theorem code214 : Laid false labels text 70871 ConLecheX86.Text.Version9.fn.kr_wcore_get 71019 :=
  .of_fast binary_wf (by decide +kernel)

theorem code215 : Laid false labels text 71019 ConLecheX86.Text.Version9.fn.kr_wcore_put 71225 :=
  .of_fast binary_wf (by decide +kernel)

theorem code216 : Laid false labels text 71225 ConLecheX86.Text.Version9.fn.kr_x_get 71410 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
