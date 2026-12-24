module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version26

/-!
# A text over the bytes of its section: Code00

The parts from 0 on, before 15, of the 537 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section `text`.
Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code0 : Laid false labels text 0 ConLecheX86.Text.Version26.fn.cl_entry 394 :=
  .of_fast binary_wf (by decide +kernel)

theorem code1 : Laid false labels text 394 ConLecheX86.Text.Version26.fn.abs_range.seg0 1263 :=
  .of_fast binary_wf (by decide +kernel)

theorem code2 : Laid false labels text 1263 ConLecheX86.Text.Version26.fn.abs_range.seg1 1811 :=
  .of_fast binary_wf (by decide +kernel)

theorem code3 : Laid false labels text 1811 ConLecheX86.Text.Version26.fn.ctx.seg0 2746 :=
  .of_fast binary_wf (by decide +kernel)

theorem code4 : Laid false labels text 2746 ConLecheX86.Text.Version26.fn.ctx.seg1 3641 :=
  .of_fast binary_wf (by decide +kernel)

theorem code5 : Laid false labels text 3641 ConLecheX86.Text.Version26.fn.ctx.seg2 3654 :=
  .of_fast binary_wf (by decide +kernel)

theorem code6 : Laid false labels text 3654 ConLecheX86.Text.Version26.fn.all_lparams_defined 4409 :=
  .of_fast binary_wf (by decide +kernel)

theorem code7 : Laid false labels text 4409 ConLecheX86.Text.Version26.fn.basis_names_ok 5075 :=
  .of_fast binary_wf (by decide +kernel)

theorem code8 : Laid false labels text 5075 ConLecheX86.Text.Version26.fn.bi_init 6052 :=
  .of_fast binary_wf (by decide +kernel)

theorem code9 : Laid false labels text 6052 ConLecheX86.Text.Version26.fn.cl_decline 6085 :=
  .of_fast binary_wf (by decide +kernel)

theorem code10 : Laid false labels text 6085 ConLecheX86.Text.Version26.fn.cl_exhausted 6118 :=
  .of_fast binary_wf (by decide +kernel)

theorem code11 : Laid false labels text 6118 ConLecheX86.Text.Version26.fn.cl_reject 6151 :=
  .of_fast binary_wf (by decide +kernel)

theorem code12 : Laid false labels text 6151 ConLecheX86.Text.Version26.fn.const_ty_at 6252 :=
  .of_fast binary_wf (by decide +kernel)

theorem code13 : Laid false labels text 6252 ConLecheX86.Text.Version26.fn.const_val_at 6448 :=
  .of_fast binary_wf (by decide +kernel)

theorem code14 : Laid false labels text 6448 ConLecheX86.Text.Version26.fn.consts_resolve 7091 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
