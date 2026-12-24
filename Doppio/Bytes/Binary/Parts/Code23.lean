module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version37

/-!
# A text over the bytes of its section: Code23

The parts from 463 on, before 474, of the 580 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code463 : Laid false labels text 178384 ConLecheX86.Text.Version37.fn.walk_wrap 178442 :=
  .of_fast binary_wf (by decide +kernel)

theorem code464 : Laid false labels text 178442 ConLecheX86.Text.Version37.fn.whnf 178825 :=
  .of_fast binary_wf (by decide +kernel)

theorem code465 : Laid false labels text 178825 ConLecheX86.Text.Version37.fn.whnf_core.seg0 179695 :=
  .of_fast binary_wf (by decide +kernel)

theorem code466 : Laid false labels text 179695 ConLecheX86.Text.Version37.fn.whnf_core.seg1 180583 :=
  .of_fast binary_wf (by decide +kernel)

theorem code467 : Laid false labels text 180583 ConLecheX86.Text.Version37.fn.whnf_core.seg2 181442 :=
  .of_fast binary_wf (by decide +kernel)

theorem code468 : Laid false labels text 181442 ConLecheX86.Text.Version37.fn.whnf_core.seg3 181502 :=
  .of_fast binary_wf (by decide +kernel)

theorem code469 : Laid false labels text 181502 ConLecheX86.Text.Version37.fn.wm_run.seg0 182436 :=
  .of_fast binary_wf (by decide +kernel)

theorem code470 : Laid false labels text 182436 ConLecheX86.Text.Version37.fn.wm_run.seg1 183453 :=
  .of_fast binary_wf (by decide +kernel)

theorem code471 : Laid false labels text 183453 ConLecheX86.Text.Version37.fn.wm_run.seg2 184503 :=
  .of_fast binary_wf (by decide +kernel)

theorem code472 : Laid false labels text 184503 ConLecheX86.Text.Version37.fn.wm_run.seg3 185468 :=
  .of_fast binary_wf (by decide +kernel)

theorem code473 : Laid false labels text 185468 ConLecheX86.Text.Version37.fn.wm_run.seg4 186413 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
