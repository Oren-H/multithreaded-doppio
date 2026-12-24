module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version26

/-!
# A text over the bytes of its section: Code29

The parts from 507 on, before 520, of the 537 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code507 : Laid false labels text 197777 ConLecheX86.Text.Version26.fn.pwm_put 197883 :=
  .of_fast binary_wf (by decide +kernel)

theorem code508 : Laid false labels text 197883 ConLecheX86.Text.Version26.fn.pa_gap 197895 :=
  .of_fast binary_wf (by decide +kernel)

theorem code509 : Laid false labels text 197895 ConLecheX86.Text.Version26.fn.ps_id 198775 :=
  .of_fast binary_wf (by decide +kernel)

theorem code510 : Laid false labels text 198775 ConLecheX86.Text.Version26.fn.wm_head 199403 :=
  .of_fast binary_wf (by decide +kernel)

theorem code511 : Laid false labels text 199403 ConLecheX86.Text.Version26.fn.res_mark 199724 :=
  .of_fast binary_wf (by decide +kernel)

theorem code512 : Laid false labels text 199724 ConLecheX86.Text.Version26.fn.cap_again.seg0 200926 :=
  .of_fast binary_wf (by decide +kernel)

theorem code513 : Laid false labels text 200926 ConLecheX86.Text.Version26.fn.cap_again.seg1 201410 :=
  .of_fast binary_wf (by decide +kernel)

theorem code514 : Laid false labels text 201410 ConLecheX86.Text.Version26.fn.cap_zero_side 202116 :=
  .of_fast binary_wf (by decide +kernel)

theorem code515 : Laid false labels text 202116 ConLecheX86.Text.Version26.fn.pa_byteval 202227 :=
  .of_fast binary_wf (by decide +kernel)

theorem code516 : Laid false labels text 202227 ConLecheX86.Text.Version26.fn.pa_decl 202984 :=
  .of_fast binary_wf (by decide +kernel)

theorem code517 : Laid false labels text 202984 ConLecheX86.Text.Version26.fn.ps_lines.seg0 204602 :=
  .of_fast binary_wf (by decide +kernel)

theorem code518 : Laid false labels text 204602 ConLecheX86.Text.Version26.fn.ps_lines.seg1 205700 :=
  .of_fast binary_wf (by decide +kernel)

theorem code519 : Laid false labels text 205700 ConLecheX86.Text.Version26.fn.ps_lines.seg2 206855 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
