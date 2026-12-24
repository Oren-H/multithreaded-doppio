module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version37

/-!
# A text over the bytes of its section: Code11

The parts from 213 on, before 238, of the 580 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code213 : Laid false labels text 82520 ConLecheX86.Text.Version37.fn.inst_lr.seg2 83480 :=
  .of_fast binary_wf (by decide +kernel)

theorem code214 : Laid false labels text 83480 ConLecheX86.Text.Version37.fn.inst_lr.seg3 84223 :=
  .of_fast binary_wf (by decide +kernel)

theorem code215 : Laid false labels text 84223 ConLecheX86.Text.Version37.fn.inst_spine 84314 :=
  .of_fast binary_wf (by decide +kernel)

theorem code216 : Laid false labels text 84314 ConLecheX86.Text.Version37.fn.iota_case_at 84408 :=
  .of_fast binary_wf (by decide +kernel)

theorem code217 : Laid false labels text 84408 ConLecheX86.Text.Version37.fn.iota_certs_full 84619 :=
  .of_fast binary_wf (by decide +kernel)

theorem code218 : Laid false labels text 84619 ConLecheX86.Text.Version37.fn.iota_index_ok 84848 :=
  .of_fast binary_wf (by decide +kernel)

theorem code219 : Laid false labels text 84848 ConLecheX86.Text.Version37.fn.iota_rec.seg0 85834 :=
  .of_fast binary_wf (by decide +kernel)

theorem code220 : Laid false labels text 85834 ConLecheX86.Text.Version37.fn.iota_rec.seg1 86298 :=
  .of_fast binary_wf (by decide +kernel)

theorem code221 : Laid false labels text 86298 ConLecheX86.Text.Version37.fn.iota_rec_at 86503 :=
  .of_fast binary_wf (by decide +kernel)

theorem code222 : Laid false labels text 86503 ConLecheX86.Text.Version37.fn.is_prop_type 86579 :=
  .of_fast binary_wf (by decide +kernel)

theorem code223 : Laid false labels text 86579 ConLecheX86.Text.Version37.fn.kr_ctty_get 86585 :=
  .of_fast binary_wf (by decide +kernel)

theorem code224 : Laid false labels text 86585 ConLecheX86.Text.Version37.fn.kr_ctty_put 86634 :=
  .of_fast binary_wf (by decide +kernel)

theorem code225 : Laid false labels text 86634 ConLecheX86.Text.Version37.fn.kr_ctval_get 86640 :=
  .of_fast binary_wf (by decide +kernel)

theorem code226 : Laid false labels text 86640 ConLecheX86.Text.Version37.fn.kr_ctval_put 86689 :=
  .of_fast binary_wf (by decide +kernel)

theorem code227 : Laid false labels text 86689 ConLecheX86.Text.Version37.fn.kr_fresh 86727 :=
  .of_fast binary_wf (by decide +kernel)

theorem code228 : Laid false labels text 86727 ConLecheX86.Text.Version37.fn.kr_type_get 86862 :=
  .of_fast binary_wf (by decide +kernel)

theorem code229 : Laid false labels text 86862 ConLecheX86.Text.Version37.fn.kr_type_put 87103 :=
  .of_fast binary_wf (by decide +kernel)

theorem code230 : Laid false labels text 87103 ConLecheX86.Text.Version37.fn.kr_wcore_get 87247 :=
  .of_fast binary_wf (by decide +kernel)

theorem code231 : Laid false labels text 87247 ConLecheX86.Text.Version37.fn.kr_wcore_put 87449 :=
  .of_fast binary_wf (by decide +kernel)

theorem code232 : Laid false labels text 87449 ConLecheX86.Text.Version37.fn.kr_x_get 87654 :=
  .of_fast binary_wf (by decide +kernel)

theorem code233 : Laid false labels text 87654 ConLecheX86.Text.Version37.fn.kr_x_seen 88128 :=
  .of_fast binary_wf (by decide +kernel)

theorem code234 : Laid false labels text 88128 ConLecheX86.Text.Version37.fn.kr_far 88322 :=
  .of_fast binary_wf (by decide +kernel)

theorem code235 : Laid false labels text 88322 ConLecheX86.Text.Version37.fn.kr_x_put 88665 :=
  .of_fast binary_wf (by decide +kernel)

theorem code236 : Laid false labels text 88665 ConLecheX86.Text.Version37.fn.lazy_delta.seg0 89649 :=
  .of_fast binary_wf (by decide +kernel)

theorem code237 : Laid false labels text 89649 ConLecheX86.Text.Version37.fn.lazy_delta.seg1 90643 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
