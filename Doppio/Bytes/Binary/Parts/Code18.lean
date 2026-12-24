module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version37

/-!
# A text over the bytes of its section: Code18

The parts from 370 on, before 382, of the 580 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code370 : Laid false labels text 136407 ConLecheX86.Text.Version37.fn.pr_hoist.seg2 136785 :=
  .of_fast binary_wf (by decide +kernel)

theorem code371 : Laid false labels text 136785 ConLecheX86.Text.Version37.fn.pr_prepare 137309 :=
  .of_fast binary_wf (by decide +kernel)

theorem code372 : Laid false labels text 137309 ConLecheX86.Text.Version37.fn.prepare_major 137512 :=
  .of_fast binary_wf (by decide +kernel)

theorem code373 : Laid false labels text 137512 ConLecheX86.Text.Version37.fn.proof_irrel 137701 :=
  .of_fast binary_wf (by decide +kernel)

theorem code374 : Laid false labels text 137701 ConLecheX86.Text.Version37.fn.prop_irrel 137798 :=
  .of_fast binary_wf (by decide +kernel)

theorem code375 : Laid false labels text 137798 ConLecheX86.Text.Version37.fn.prop_pw.seg0 138567 :=
  .of_fast binary_wf (by decide +kernel)

theorem code376 : Laid false labels text 138567 ConLecheX86.Text.Version37.fn.prop_pw.seg1 139003 :=
  .of_fast binary_wf (by decide +kernel)

theorem code377 : Laid false labels text 139003 ConLecheX86.Text.Version37.fn.ps_plain.seg0 140574 :=
  .of_fast binary_wf (by decide +kernel)

theorem code378 : Laid false labels text 140574 ConLecheX86.Text.Version37.fn.ps_plain.seg1 141655 :=
  .of_fast binary_wf (by decide +kernel)

theorem code379 : Laid false labels text 141655 ConLecheX86.Text.Version37.fn.ps_plain.seg2 142813 :=
  .of_fast binary_wf (by decide +kernel)

theorem code380 : Laid false labels text 142813 ConLecheX86.Text.Version37.fn.ps_plain.seg3 144014 :=
  .of_fast binary_wf (by decide +kernel)

theorem code381 : Laid false labels text 144014 ConLecheX86.Text.Version37.fn.ps_plain.seg4 145220 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
