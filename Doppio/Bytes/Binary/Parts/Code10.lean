module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version26

/-!
# A text over the bytes of its section: Code10

The parts from 194 on, before 205, of the 537 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code194 : Laid false labels text 65916 ConLecheX86.Text.Version26.fn.infer.seg4 66943 :=
  .of_fast binary_wf (by decide +kernel)

theorem code195 : Laid false labels text 66943 ConLecheX86.Text.Version26.fn.infer.seg5 67994 :=
  .of_fast binary_wf (by decide +kernel)

theorem code196 : Laid false labels text 67994 ConLecheX86.Text.Version26.fn.infer.seg6 68423 :=
  .of_fast binary_wf (by decide +kernel)

theorem code197 : Laid false labels text 68423 ConLecheX86.Text.Version26.fn.inst_lift.seg0 69307 :=
  .of_fast binary_wf (by decide +kernel)

theorem code198 : Laid false labels text 69307 ConLecheX86.Text.Version26.fn.inst_lift.seg1 69653 :=
  .of_fast binary_wf (by decide +kernel)

theorem code199 : Laid false labels text 69653 ConLecheX86.Text.Version26.fn.inst_list 69658 :=
  .of_fast binary_wf (by decide +kernel)

theorem code200 : Laid false labels text 69658 ConLecheX86.Text.Version26.fn.inst_lparams.seg0 70571 :=
  .of_fast binary_wf (by decide +kernel)

theorem code201 : Laid false labels text 70571 ConLecheX86.Text.Version26.fn.inst_lparams.seg1 70624 :=
  .of_fast binary_wf (by decide +kernel)

theorem code202 : Laid false labels text 70624 ConLecheX86.Text.Version26.fn.inst_rev 71241 :=
  .of_fast binary_wf (by decide +kernel)

theorem code203 : Laid false labels text 71241 ConLecheX86.Text.Version26.fn.inst_rev_m.seg0 72138 :=
  .of_fast binary_wf (by decide +kernel)

theorem code204 : Laid false labels text 72138 ConLecheX86.Text.Version26.fn.inst_rev_m.seg1 73107 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
