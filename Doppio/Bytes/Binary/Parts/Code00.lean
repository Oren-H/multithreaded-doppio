module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version37

/-!
# A text over the bytes of its section: Code00

The parts from 0 on, before 15, of the 580 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section `text`.
Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code0 : Laid false labels text 0 ConLecheX86.Text.Version37.fn.cl_entry 394 :=
  .of_fast binary_wf (by decide +kernel)

theorem code1 : Laid false labels text 394 ConLecheX86.Text.Version37.fn.abs_range.seg0 1248 :=
  .of_fast binary_wf (by decide +kernel)

theorem code2 : Laid false labels text 1248 ConLecheX86.Text.Version37.fn.abs_range.seg1 2060 :=
  .of_fast binary_wf (by decide +kernel)

theorem code3 : Laid false labels text 2060 ConLecheX86.Text.Version37.fn.ctx.seg0 2993 :=
  .of_fast binary_wf (by decide +kernel)

theorem code4 : Laid false labels text 2993 ConLecheX86.Text.Version37.fn.ctx.seg1 3967 :=
  .of_fast binary_wf (by decide +kernel)

theorem code5 : Laid false labels text 3967 ConLecheX86.Text.Version37.fn.ctx.seg2 4159 :=
  .of_fast binary_wf (by decide +kernel)

theorem code6 : Laid false labels text 4159 ConLecheX86.Text.Version37.fn.all_lparams_defined 4914 :=
  .of_fast binary_wf (by decide +kernel)

theorem code7 : Laid false labels text 4914 ConLecheX86.Text.Version37.fn.basis_names_ok 5580 :=
  .of_fast binary_wf (by decide +kernel)

theorem code8 : Laid false labels text 5580 ConLecheX86.Text.Version37.fn.bi_init 6557 :=
  .of_fast binary_wf (by decide +kernel)

theorem code9 : Laid false labels text 6557 ConLecheX86.Text.Version37.fn.cl_decline 6590 :=
  .of_fast binary_wf (by decide +kernel)

theorem code10 : Laid false labels text 6590 ConLecheX86.Text.Version37.fn.cl_exhausted 6623 :=
  .of_fast binary_wf (by decide +kernel)

theorem code11 : Laid false labels text 6623 ConLecheX86.Text.Version37.fn.cl_reject 6656 :=
  .of_fast binary_wf (by decide +kernel)

theorem code12 : Laid false labels text 6656 ConLecheX86.Text.Version37.fn.const_ty_at 6757 :=
  .of_fast binary_wf (by decide +kernel)

theorem code13 : Laid false labels text 6757 ConLecheX86.Text.Version37.fn.const_val_at 6953 :=
  .of_fast binary_wf (by decide +kernel)

theorem code14 : Laid false labels text 6953 ConLecheX86.Text.Version37.fn.consts_resolve 7845 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
