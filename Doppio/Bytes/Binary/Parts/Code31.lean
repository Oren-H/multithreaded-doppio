module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version29

/-!
# A text over the bytes of its section: Code31

The parts from 529 on, before 545, of the 545 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code529 : Laid false labels text 217554 ConLecheX86.Text.Version29.fn.ps_lines.seg12 218756 :=
  .of_fast binary_wf (by decide +kernel)

theorem code530 : Laid false labels text 218756 ConLecheX86.Text.Version29.fn.ps_lines.seg13 219942 :=
  .of_fast binary_wf (by decide +kernel)

theorem code531 : Laid false labels text 219942 ConLecheX86.Text.Version29.fn.ps_lines.seg14 221091 :=
  .of_fast binary_wf (by decide +kernel)

theorem code532 : Laid false labels text 221091 ConLecheX86.Text.Version29.fn.ps_lines.seg15 222280 :=
  .of_fast binary_wf (by decide +kernel)

theorem code533 : Laid false labels text 222280 ConLecheX86.Text.Version29.fn.ps_lines.seg16 223369 :=
  .of_fast binary_wf (by decide +kernel)

theorem code534 : Laid false labels text 223369 ConLecheX86.Text.Version29.fn.ps_lines.seg17 223666 :=
  .of_fast binary_wf (by decide +kernel)

theorem code535 : Laid false labels text 223666 ConLecheX86.Text.Version29.fn.msk_off 223740 :=
  .of_fast binary_wf (by decide +kernel)

theorem code536 : Laid false labels text 223740 ConLecheX86.Text.Version29.fn.st_app_far 223876 :=
  .of_fast binary_wf (by decide +kernel)

theorem code537 : Laid false labels text 223876 ConLecheX86.Text.Version29.fn.kr_x2 224137 :=
  .of_fast binary_wf (by decide +kernel)

theorem code538 : Laid false labels text 224137 ConLecheX86.Text.Version29.fn.kr_x_put_w 224392 :=
  .of_fast binary_wf (by decide +kernel)

theorem code539 : Laid false labels text 224392 ConLecheX86.Text.Version29.fn.rule_spare 224631 :=
  .of_fast binary_wf (by decide +kernel)

theorem code540 : Laid false labels text 224631 ConLecheX86.Text.Version29.fn.asks 225384 :=
  .of_fast binary_wf (by decide +kernel)

theorem code541 : Laid false labels text 225384 ConLecheX86.Text.Version29.fn.x2_ends 225606 :=
  .of_fast binary_wf (by decide +kernel)

theorem code542 : Laid false labels text 225606 ConLecheX86.Text.Version29.fn.cl_again_more 225744 :=
  .of_fast binary_wf (by decide +kernel)

theorem code543 : Laid false labels text 225744 ConLecheX86.Text.Version29.fn.defeq_two_types 225792 :=
  .of_fast binary_wf (by decide +kernel)

theorem code544 : Laid false labels text 225792 ConLecheX86.Text.Version29.fn.inst_low 225877 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
