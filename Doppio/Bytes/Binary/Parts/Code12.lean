module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version37

/-!
# A text over the bytes of its section: Code12

The parts from 238 on, before 254, of the 580 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code238 : Laid false labels text 90643 ConLecheX86.Text.Version37.fn.lazy_delta_proj 90818 :=
  .of_fast binary_wf (by decide +kernel)

theorem code239 : Laid false labels text 90818 ConLecheX86.Text.Version37.fn.lazy_delta_step.seg0 91744 :=
  .of_fast binary_wf (by decide +kernel)

theorem code240 : Laid false labels text 91744 ConLecheX86.Text.Version37.fn.lazy_delta_step.seg1 91788 :=
  .of_fast binary_wf (by decide +kernel)

theorem code241 : Laid false labels text 91788 ConLecheX86.Text.Version37.fn.proj_field.seg0 92645 :=
  .of_fast binary_wf (by decide +kernel)

theorem code242 : Laid false labels text 92645 ConLecheX86.Text.Version37.fn.proj_field.seg1 92717 :=
  .of_fast binary_wf (by decide +kernel)

theorem code243 : Laid false labels text 92717 ConLecheX86.Text.Version37.fn.proj_mask.seg0 93648 :=
  .of_fast binary_wf (by decide +kernel)

theorem code244 : Laid false labels text 93648 ConLecheX86.Text.Version37.fn.proj_mask.seg1 94398 :=
  .of_fast binary_wf (by decide +kernel)

theorem code245 : Laid false labels text 94398 ConLecheX86.Text.Version37.fn.leaf_guard.seg0 95409 :=
  .of_fast binary_wf (by decide +kernel)

theorem code246 : Laid false labels text 95409 ConLecheX86.Text.Version37.fn.leaf_guard.seg1 95615 :=
  .of_fast binary_wf (by decide +kernel)

theorem code247 : Laid false labels text 95615 ConLecheX86.Text.Version37.fn.leqv_get 95676 :=
  .of_fast binary_wf (by decide +kernel)

theorem code248 : Laid false labels text 95676 ConLecheX86.Text.Version37.fn.leqv_put 95739 :=
  .of_fast binary_wf (by decide +kernel)

theorem code249 : Laid false labels text 95739 ConLecheX86.Text.Version37.fn.lift_loose.seg0 96574 :=
  .of_fast binary_wf (by decide +kernel)

theorem code250 : Laid false labels text 96574 ConLecheX86.Text.Version37.fn.lift_loose.seg1 96692 :=
  .of_fast binary_wf (by decide +kernel)

theorem code251 : Laid false labels text 96692 ConLecheX86.Text.Version37.fn.lit_major_to_ctor 97095 :=
  .of_fast binary_wf (by decide +kernel)

theorem code252 : Laid false labels text 97095 ConLecheX86.Text.Version37.fn.lit_ok 97446 :=
  .of_fast binary_wf (by decide +kernel)

theorem code253 : Laid false labels text 97446 ConLecheX86.Text.Version37.fn.byte_env 98135 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
