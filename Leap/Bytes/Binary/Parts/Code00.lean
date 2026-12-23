module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code00

The parts from 0 on, before 13, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section `text`.
Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code0 : Laid false labels text 0 ConLecheX86.Text.Version14.fn.cl_entry 394 :=
  .of_fast binary_wf (by decide +kernel)

theorem code1 : Laid false labels text 394 ConLecheX86.Text.Version14.fn.abs_range.seg0 1263 :=
  .of_fast binary_wf (by decide +kernel)

theorem code2 : Laid false labels text 1263 ConLecheX86.Text.Version14.fn.abs_range.seg1 1811 :=
  .of_fast binary_wf (by decide +kernel)

theorem code3 : Laid false labels text 1811 ConLecheX86.Text.Version14.fn.all_lparams_defined 2452 :=
  .of_fast binary_wf (by decide +kernel)

theorem code4 : Laid false labels text 2452 ConLecheX86.Text.Version14.fn.basis_names_ok 3118 :=
  .of_fast binary_wf (by decide +kernel)

theorem code5 : Laid false labels text 3118 ConLecheX86.Text.Version14.fn.bi_init 4098 :=
  .of_fast binary_wf (by decide +kernel)

theorem code6 : Laid false labels text 4098 ConLecheX86.Text.Version14.fn.check_constant_val 4374 :=
  .of_fast binary_wf (by decide +kernel)

theorem code7 : Laid false labels text 4374 ConLecheX86.Text.Version14.fn.cl_decline 4407 :=
  .of_fast binary_wf (by decide +kernel)

theorem code8 : Laid false labels text 4407 ConLecheX86.Text.Version14.fn.cl_exhausted 4440 :=
  .of_fast binary_wf (by decide +kernel)

theorem code9 : Laid false labels text 4440 ConLecheX86.Text.Version14.fn.cl_reject 4473 :=
  .of_fast binary_wf (by decide +kernel)

theorem code10 : Laid false labels text 4473 ConLecheX86.Text.Version14.fn.const_ty_at 4570 :=
  .of_fast binary_wf (by decide +kernel)

theorem code11 : Laid false labels text 4570 ConLecheX86.Text.Version14.fn.const_val_at 4760 :=
  .of_fast binary_wf (by decide +kernel)

theorem code12 : Laid false labels text 4760 ConLecheX86.Text.Version14.fn.consts_resolve 5403 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
