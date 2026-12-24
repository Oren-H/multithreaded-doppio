module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version26

/-!
# A text over the bytes of its section: Code20

The parts from 370 on, before 381, of the 537 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code370 : Laid false labels text 133630 ConLecheX86.Text.Version26.fn.pr_prepare 134154 :=
  .of_fast binary_wf (by decide +kernel)

theorem code371 : Laid false labels text 134154 ConLecheX86.Text.Version26.fn.prepare_major 134357 :=
  .of_fast binary_wf (by decide +kernel)

theorem code372 : Laid false labels text 134357 ConLecheX86.Text.Version26.fn.proof_irrel 134546 :=
  .of_fast binary_wf (by decide +kernel)

theorem code373 : Laid false labels text 134546 ConLecheX86.Text.Version26.fn.prop_irrel 134643 :=
  .of_fast binary_wf (by decide +kernel)

theorem code374 : Laid false labels text 134643 ConLecheX86.Text.Version26.fn.prop_pw.seg0 135412 :=
  .of_fast binary_wf (by decide +kernel)

theorem code375 : Laid false labels text 135412 ConLecheX86.Text.Version26.fn.prop_pw.seg1 135848 :=
  .of_fast binary_wf (by decide +kernel)

theorem code376 : Laid false labels text 135848 ConLecheX86.Text.Version26.fn.ps_plain.seg0 137419 :=
  .of_fast binary_wf (by decide +kernel)

theorem code377 : Laid false labels text 137419 ConLecheX86.Text.Version26.fn.ps_plain.seg1 138500 :=
  .of_fast binary_wf (by decide +kernel)

theorem code378 : Laid false labels text 138500 ConLecheX86.Text.Version26.fn.ps_plain.seg2 139658 :=
  .of_fast binary_wf (by decide +kernel)

theorem code379 : Laid false labels text 139658 ConLecheX86.Text.Version26.fn.ps_plain.seg3 140859 :=
  .of_fast binary_wf (by decide +kernel)

theorem code380 : Laid false labels text 140859 ConLecheX86.Text.Version26.fn.ps_plain.seg4 142065 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
