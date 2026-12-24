module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version26

/-!
# A text over the bytes of its section: Code12

The parts from 213 on, before 236, of the 537 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code213 : Laid false labels text 79724 ConLecheX86.Text.Version26.fn.inst_lr.seg2 80697 :=
  .of_fast binary_wf (by decide +kernel)

theorem code214 : Laid false labels text 80697 ConLecheX86.Text.Version26.fn.inst_lr.seg3 81426 :=
  .of_fast binary_wf (by decide +kernel)

theorem code215 : Laid false labels text 81426 ConLecheX86.Text.Version26.fn.inst_spine 81517 :=
  .of_fast binary_wf (by decide +kernel)

theorem code216 : Laid false labels text 81517 ConLecheX86.Text.Version26.fn.iota_case_at 81611 :=
  .of_fast binary_wf (by decide +kernel)

theorem code217 : Laid false labels text 81611 ConLecheX86.Text.Version26.fn.iota_certs_full 81822 :=
  .of_fast binary_wf (by decide +kernel)

theorem code218 : Laid false labels text 81822 ConLecheX86.Text.Version26.fn.iota_index_ok 82051 :=
  .of_fast binary_wf (by decide +kernel)

theorem code219 : Laid false labels text 82051 ConLecheX86.Text.Version26.fn.iota_rec.seg0 83037 :=
  .of_fast binary_wf (by decide +kernel)

theorem code220 : Laid false labels text 83037 ConLecheX86.Text.Version26.fn.iota_rec.seg1 83501 :=
  .of_fast binary_wf (by decide +kernel)

theorem code221 : Laid false labels text 83501 ConLecheX86.Text.Version26.fn.iota_rec_at 83706 :=
  .of_fast binary_wf (by decide +kernel)

theorem code222 : Laid false labels text 83706 ConLecheX86.Text.Version26.fn.is_prop_type 83782 :=
  .of_fast binary_wf (by decide +kernel)

theorem code223 : Laid false labels text 83782 ConLecheX86.Text.Version26.fn.kr_ctty_get 83788 :=
  .of_fast binary_wf (by decide +kernel)

theorem code224 : Laid false labels text 83788 ConLecheX86.Text.Version26.fn.kr_ctty_put 83837 :=
  .of_fast binary_wf (by decide +kernel)

theorem code225 : Laid false labels text 83837 ConLecheX86.Text.Version26.fn.kr_ctval_get 83843 :=
  .of_fast binary_wf (by decide +kernel)

theorem code226 : Laid false labels text 83843 ConLecheX86.Text.Version26.fn.kr_ctval_put 83892 :=
  .of_fast binary_wf (by decide +kernel)

theorem code227 : Laid false labels text 83892 ConLecheX86.Text.Version26.fn.kr_fresh 83930 :=
  .of_fast binary_wf (by decide +kernel)

theorem code228 : Laid false labels text 83930 ConLecheX86.Text.Version26.fn.kr_type_get 84065 :=
  .of_fast binary_wf (by decide +kernel)

theorem code229 : Laid false labels text 84065 ConLecheX86.Text.Version26.fn.kr_type_put 84306 :=
  .of_fast binary_wf (by decide +kernel)

theorem code230 : Laid false labels text 84306 ConLecheX86.Text.Version26.fn.kr_wcore_get 84450 :=
  .of_fast binary_wf (by decide +kernel)

theorem code231 : Laid false labels text 84450 ConLecheX86.Text.Version26.fn.kr_wcore_put 84652 :=
  .of_fast binary_wf (by decide +kernel)

theorem code232 : Laid false labels text 84652 ConLecheX86.Text.Version26.fn.kr_x_get 84857 :=
  .of_fast binary_wf (by decide +kernel)

theorem code233 : Laid false labels text 84857 ConLecheX86.Text.Version26.fn.kr_x_seen 85331 :=
  .of_fast binary_wf (by decide +kernel)

theorem code234 : Laid false labels text 85331 ConLecheX86.Text.Version26.fn.kr_far 85525 :=
  .of_fast binary_wf (by decide +kernel)

theorem code235 : Laid false labels text 85525 ConLecheX86.Text.Version26.fn.kr_x_put 85868 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
