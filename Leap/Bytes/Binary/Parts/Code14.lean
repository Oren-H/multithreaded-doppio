module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code14

The parts from 205 on, before 224, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code205 : Laid false labels text 72238 ConLecheX86.Text.Version14.fn.inst_lr.seg1 73246 :=
  .of_fast binary_wf (by decide +kernel)

theorem code206 : Laid false labels text 73246 ConLecheX86.Text.Version14.fn.inst_lr.seg2 73585 :=
  .of_fast binary_wf (by decide +kernel)

theorem code207 : Laid false labels text 73585 ConLecheX86.Text.Version14.fn.inst_spine 73676 :=
  .of_fast binary_wf (by decide +kernel)

theorem code208 : Laid false labels text 73676 ConLecheX86.Text.Version14.fn.iota_case_at 73764 :=
  .of_fast binary_wf (by decide +kernel)

theorem code209 : Laid false labels text 73764 ConLecheX86.Text.Version14.fn.iota_certs_full 73975 :=
  .of_fast binary_wf (by decide +kernel)

theorem code210 : Laid false labels text 73975 ConLecheX86.Text.Version14.fn.iota_index_ok 74204 :=
  .of_fast binary_wf (by decide +kernel)

theorem code211 : Laid false labels text 74204 ConLecheX86.Text.Version14.fn.iota_rec.seg0 75189 :=
  .of_fast binary_wf (by decide +kernel)

theorem code212 : Laid false labels text 75189 ConLecheX86.Text.Version14.fn.iota_rec.seg1 75650 :=
  .of_fast binary_wf (by decide +kernel)

theorem code213 : Laid false labels text 75650 ConLecheX86.Text.Version14.fn.iota_rec_at 75855 :=
  .of_fast binary_wf (by decide +kernel)

theorem code214 : Laid false labels text 75855 ConLecheX86.Text.Version14.fn.is_prop_type 75931 :=
  .of_fast binary_wf (by decide +kernel)

theorem code215 : Laid false labels text 75931 ConLecheX86.Text.Version14.fn.kr_ctty_get 75937 :=
  .of_fast binary_wf (by decide +kernel)

theorem code216 : Laid false labels text 75937 ConLecheX86.Text.Version14.fn.kr_ctty_put 75986 :=
  .of_fast binary_wf (by decide +kernel)

theorem code217 : Laid false labels text 75986 ConLecheX86.Text.Version14.fn.kr_ctval_get 75992 :=
  .of_fast binary_wf (by decide +kernel)

theorem code218 : Laid false labels text 75992 ConLecheX86.Text.Version14.fn.kr_ctval_put 76041 :=
  .of_fast binary_wf (by decide +kernel)

theorem code219 : Laid false labels text 76041 ConLecheX86.Text.Version14.fn.kr_fresh 76079 :=
  .of_fast binary_wf (by decide +kernel)

theorem code220 : Laid false labels text 76079 ConLecheX86.Text.Version14.fn.kr_type_get 76218 :=
  .of_fast binary_wf (by decide +kernel)

theorem code221 : Laid false labels text 76218 ConLecheX86.Text.Version14.fn.kr_type_put 76431 :=
  .of_fast binary_wf (by decide +kernel)

theorem code222 : Laid false labels text 76431 ConLecheX86.Text.Version14.fn.kr_wcore_get 76579 :=
  .of_fast binary_wf (by decide +kernel)

theorem code223 : Laid false labels text 76579 ConLecheX86.Text.Version14.fn.kr_wcore_put 76785 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
