module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version37

/-!
# A text over the bytes of its section: Code26

The parts from 509 on, before 522, of the 580 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code509 : Laid false labels text 201124 ConLecheX86.Text.Version37.fn.pwm_put 201230 :=
  .of_fast binary_wf (by decide +kernel)

theorem code510 : Laid false labels text 201230 ConLecheX86.Text.Version37.fn.pa_gap 201242 :=
  .of_fast binary_wf (by decide +kernel)

theorem code511 : Laid false labels text 201242 ConLecheX86.Text.Version37.fn.ps_id 202122 :=
  .of_fast binary_wf (by decide +kernel)

theorem code512 : Laid false labels text 202122 ConLecheX86.Text.Version37.fn.wm_head 202750 :=
  .of_fast binary_wf (by decide +kernel)

theorem code513 : Laid false labels text 202750 ConLecheX86.Text.Version37.fn.res_mark 203071 :=
  .of_fast binary_wf (by decide +kernel)

theorem code514 : Laid false labels text 203071 ConLecheX86.Text.Version37.fn.cap_again.seg0 204120 :=
  .of_fast binary_wf (by decide +kernel)

theorem code515 : Laid false labels text 204120 ConLecheX86.Text.Version37.fn.cap_again.seg1 204757 :=
  .of_fast binary_wf (by decide +kernel)

theorem code516 : Laid false labels text 204757 ConLecheX86.Text.Version37.fn.cap_zero_side 205463 :=
  .of_fast binary_wf (by decide +kernel)

theorem code517 : Laid false labels text 205463 ConLecheX86.Text.Version37.fn.pa_byteval 205574 :=
  .of_fast binary_wf (by decide +kernel)

theorem code518 : Laid false labels text 205574 ConLecheX86.Text.Version37.fn.pa_decl 206331 :=
  .of_fast binary_wf (by decide +kernel)

theorem code519 : Laid false labels text 206331 ConLecheX86.Text.Version37.fn.ps_lines.seg0 207949 :=
  .of_fast binary_wf (by decide +kernel)

theorem code520 : Laid false labels text 207949 ConLecheX86.Text.Version37.fn.ps_lines.seg1 209035 :=
  .of_fast binary_wf (by decide +kernel)

theorem code521 : Laid false labels text 209035 ConLecheX86.Text.Version37.fn.ps_lines.seg2 210198 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
