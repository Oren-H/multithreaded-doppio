module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version37

/-!
# A text over the bytes of its section: Code09

The parts from 193 on, before 204, of the 580 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code193 : Laid false labels text 67265 ConLecheX86.Text.Version37.fn.infer.seg3 68212 :=
  .of_fast binary_wf (by decide +kernel)

theorem code194 : Laid false labels text 68212 ConLecheX86.Text.Version37.fn.infer.seg4 69233 :=
  .of_fast binary_wf (by decide +kernel)

theorem code195 : Laid false labels text 69233 ConLecheX86.Text.Version37.fn.infer.seg5 70274 :=
  .of_fast binary_wf (by decide +kernel)

theorem code196 : Laid false labels text 70274 ConLecheX86.Text.Version37.fn.infer.seg6 70695 :=
  .of_fast binary_wf (by decide +kernel)

theorem code197 : Laid false labels text 70695 ConLecheX86.Text.Version37.fn.inst_lift.seg0 71533 :=
  .of_fast binary_wf (by decide +kernel)

theorem code198 : Laid false labels text 71533 ConLecheX86.Text.Version37.fn.inst_lift.seg1 72066 :=
  .of_fast binary_wf (by decide +kernel)

theorem code199 : Laid false labels text 72066 ConLecheX86.Text.Version37.fn.inst_list 72071 :=
  .of_fast binary_wf (by decide +kernel)

theorem code200 : Laid false labels text 72071 ConLecheX86.Text.Version37.fn.inst_lparams.seg0 72984 :=
  .of_fast binary_wf (by decide +kernel)

theorem code201 : Laid false labels text 72984 ConLecheX86.Text.Version37.fn.inst_lparams.seg1 73037 :=
  .of_fast binary_wf (by decide +kernel)

theorem code202 : Laid false labels text 73037 ConLecheX86.Text.Version37.fn.inst_rev 73654 :=
  .of_fast binary_wf (by decide +kernel)

theorem code203 : Laid false labels text 73654 ConLecheX86.Text.Version37.fn.inst_rev_m.seg0 74577 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
