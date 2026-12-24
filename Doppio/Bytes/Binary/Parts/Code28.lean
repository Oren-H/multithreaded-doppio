module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version30

/-!
# A text over the bytes of its section: Code28

The parts from 498 on, before 512, of the 545 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code498 : Laid false labels text 193086 ConLecheX86.Text.Version30.fn.pn_data 193086 :=
  .of_fast binary_wf (by decide +kernel)

theorem code499 : Laid false labels text 193086 ConLecheX86.Text.Version30.fn.lpu 193891 :=
  .of_fast binary_wf (by decide +kernel)

theorem code500 : Laid false labels text 193891 ConLecheX86.Text.Version30.fn.dom_match 194480 :=
  .of_fast binary_wf (by decide +kernel)

theorem code501 : Laid false labels text 194480 ConLecheX86.Text.Version30.fn.dom_match_lv 194983 :=
  .of_fast binary_wf (by decide +kernel)

theorem code502 : Laid false labels text 194983 ConLecheX86.Text.Version30.fn.st_gen_var_ls 195208 :=
  .of_fast binary_wf (by decide +kernel)

theorem code503 : Laid false labels text 195208 ConLecheX86.Text.Version30.fn.inst_lparams_x.seg0 196124 :=
  .of_fast binary_wf (by decide +kernel)

theorem code504 : Laid false labels text 196124 ConLecheX86.Text.Version30.fn.inst_lparams_x.seg1 196873 :=
  .of_fast binary_wf (by decide +kernel)

theorem code505 : Laid false labels text 196873 ConLecheX86.Text.Version30.fn.dom_match_go0 197031 :=
  .of_fast binary_wf (by decide +kernel)

theorem code506 : Laid false labels text 197031 ConLecheX86.Text.Version30.fn.lpu2 197777 :=
  .of_fast binary_wf (by decide +kernel)

theorem code507 : Laid false labels text 197777 ConLecheX86.Text.Version30.fn.pwm_put 197883 :=
  .of_fast binary_wf (by decide +kernel)

theorem code508 : Laid false labels text 197883 ConLecheX86.Text.Version30.fn.pa_gap 197895 :=
  .of_fast binary_wf (by decide +kernel)

theorem code509 : Laid false labels text 197895 ConLecheX86.Text.Version30.fn.ps_id 198775 :=
  .of_fast binary_wf (by decide +kernel)

theorem code510 : Laid false labels text 198775 ConLecheX86.Text.Version30.fn.wm_head 199403 :=
  .of_fast binary_wf (by decide +kernel)

theorem code511 : Laid false labels text 199403 ConLecheX86.Text.Version30.fn.res_mark 199724 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
