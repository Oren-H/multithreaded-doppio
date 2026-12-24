module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version26

/-!
# A text over the bytes of its section: Code13

The parts from 236 on, before 249, of the 537 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code236 : Laid false labels text 85868 ConLecheX86.Text.Version26.fn.lazy_delta.seg0 86852 :=
  .of_fast binary_wf (by decide +kernel)

theorem code237 : Laid false labels text 86852 ConLecheX86.Text.Version26.fn.lazy_delta.seg1 87846 :=
  .of_fast binary_wf (by decide +kernel)

theorem code238 : Laid false labels text 87846 ConLecheX86.Text.Version26.fn.lazy_delta_proj 88021 :=
  .of_fast binary_wf (by decide +kernel)

theorem code239 : Laid false labels text 88021 ConLecheX86.Text.Version26.fn.lazy_delta_step.seg0 88947 :=
  .of_fast binary_wf (by decide +kernel)

theorem code240 : Laid false labels text 88947 ConLecheX86.Text.Version26.fn.lazy_delta_step.seg1 88991 :=
  .of_fast binary_wf (by decide +kernel)

theorem code241 : Laid false labels text 88991 ConLecheX86.Text.Version26.fn.proj_field.seg0 89848 :=
  .of_fast binary_wf (by decide +kernel)

theorem code242 : Laid false labels text 89848 ConLecheX86.Text.Version26.fn.proj_field.seg1 89920 :=
  .of_fast binary_wf (by decide +kernel)

theorem code243 : Laid false labels text 89920 ConLecheX86.Text.Version26.fn.proj_mask.seg0 90851 :=
  .of_fast binary_wf (by decide +kernel)

theorem code244 : Laid false labels text 90851 ConLecheX86.Text.Version26.fn.proj_mask.seg1 91601 :=
  .of_fast binary_wf (by decide +kernel)

theorem code245 : Laid false labels text 91601 ConLecheX86.Text.Version26.fn.leaf_guard 92460 :=
  .of_fast binary_wf (by decide +kernel)

theorem code246 : Laid false labels text 92460 ConLecheX86.Text.Version26.fn.leqv_get 92521 :=
  .of_fast binary_wf (by decide +kernel)

theorem code247 : Laid false labels text 92521 ConLecheX86.Text.Version26.fn.leqv_put 92584 :=
  .of_fast binary_wf (by decide +kernel)

theorem code248 : Laid false labels text 92584 ConLecheX86.Text.Version26.fn.lift_loose.seg0 93419 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
