module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version37

/-!
# A text over the bytes of its section: Code28

The parts from 531 on, before 548, of the 580 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code531 : Laid false labels text 220875 ConLecheX86.Text.Version37.fn.ps_lines.seg12 222075 :=
  .of_fast binary_wf (by decide +kernel)

theorem code532 : Laid false labels text 222075 ConLecheX86.Text.Version37.fn.ps_lines.seg13 223256 :=
  .of_fast binary_wf (by decide +kernel)

theorem code533 : Laid false labels text 223256 ConLecheX86.Text.Version37.fn.ps_lines.seg14 224399 :=
  .of_fast binary_wf (by decide +kernel)

theorem code534 : Laid false labels text 224399 ConLecheX86.Text.Version37.fn.ps_lines.seg15 225593 :=
  .of_fast binary_wf (by decide +kernel)

theorem code535 : Laid false labels text 225593 ConLecheX86.Text.Version37.fn.ps_lines.seg16 226691 :=
  .of_fast binary_wf (by decide +kernel)

theorem code536 : Laid false labels text 226691 ConLecheX86.Text.Version37.fn.ps_lines.seg17 227013 :=
  .of_fast binary_wf (by decide +kernel)

theorem code537 : Laid false labels text 227013 ConLecheX86.Text.Version37.fn.msk_off 227087 :=
  .of_fast binary_wf (by decide +kernel)

theorem code538 : Laid false labels text 227087 ConLecheX86.Text.Version37.fn.st_app_far 227223 :=
  .of_fast binary_wf (by decide +kernel)

theorem code539 : Laid false labels text 227223 ConLecheX86.Text.Version37.fn.kr_x2 227484 :=
  .of_fast binary_wf (by decide +kernel)

theorem code540 : Laid false labels text 227484 ConLecheX86.Text.Version37.fn.kr_x_put_w 227739 :=
  .of_fast binary_wf (by decide +kernel)

theorem code541 : Laid false labels text 227739 ConLecheX86.Text.Version37.fn.rule_spare 227978 :=
  .of_fast binary_wf (by decide +kernel)

theorem code542 : Laid false labels text 227978 ConLecheX86.Text.Version37.fn.asks 228731 :=
  .of_fast binary_wf (by decide +kernel)

theorem code543 : Laid false labels text 228731 ConLecheX86.Text.Version37.fn.x2_ends 228953 :=
  .of_fast binary_wf (by decide +kernel)

theorem code544 : Laid false labels text 228953 ConLecheX86.Text.Version37.fn.cl_again_more 229091 :=
  .of_fast binary_wf (by decide +kernel)

theorem code545 : Laid false labels text 229091 ConLecheX86.Text.Version37.fn.defeq_two_types 229292 :=
  .of_fast binary_wf (by decide +kernel)

theorem code546 : Laid false labels text 229292 ConLecheX86.Text.Version37.fn.inst_low 229441 :=
  .of_fast binary_wf (by decide +kernel)

theorem code547 : Laid false labels text 229441 ConLecheX86.Text.Version37.fn.walk_keep.seg0 230478 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
