module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version26

/-!
# A text over the bytes of its section: Code22

The parts from 388 on, before 407, of the 537 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code388 : Laid false labels text 150150 ConLecheX86.Text.Version26.fn.ps_plain.seg12 151323 :=
  .of_fast binary_wf (by decide +kernel)

theorem code389 : Laid false labels text 151323 ConLecheX86.Text.Version26.fn.ps_plain.seg13 152448 :=
  .of_fast binary_wf (by decide +kernel)

theorem code390 : Laid false labels text 152448 ConLecheX86.Text.Version26.fn.ps_plain.seg14 153598 :=
  .of_fast binary_wf (by decide +kernel)

theorem code391 : Laid false labels text 153598 ConLecheX86.Text.Version26.fn.ps_plain.seg15 154740 :=
  .of_fast binary_wf (by decide +kernel)

theorem code392 : Laid false labels text 154740 ConLecheX86.Text.Version26.fn.ps_plain.seg16 155217 :=
  .of_fast binary_wf (by decide +kernel)

theorem code393 : Laid false labels text 155217 ConLecheX86.Text.Version26.fn.ps_nat 155533 :=
  .of_fast binary_wf (by decide +kernel)

theorem code394 : Laid false labels text 155533 ConLecheX86.Text.Version26.fn.ps_skip_ws 155563 :=
  .of_fast binary_wf (by decide +kernel)

theorem code395 : Laid false labels text 155563 ConLecheX86.Text.Version26.fn.ps_str.seg0 156561 :=
  .of_fast binary_wf (by decide +kernel)

theorem code396 : Laid false labels text 156561 ConLecheX86.Text.Version26.fn.ps_str.seg1 156800 :=
  .of_fast binary_wf (by decide +kernel)

theorem code397 : Laid false labels text 156800 ConLecheX86.Text.Version26.fn.pv_alls 156879 :=
  .of_fast binary_wf (by decide +kernel)

theorem code398 : Laid false labels text 156879 ConLecheX86.Text.Version26.fn.pv_ctors 157123 :=
  .of_fast binary_wf (by decide +kernel)

theorem code399 : Laid false labels text 157123 ConLecheX86.Text.Version26.fn.pv_flags 157188 :=
  .of_fast binary_wf (by decide +kernel)

theorem code400 : Laid false labels text 157188 ConLecheX86.Text.Version26.fn.pv_flat 157357 :=
  .of_fast binary_wf (by decide +kernel)

theorem code401 : Laid false labels text 157357 ConLecheX86.Text.Version26.fn.pv_names_eq 157401 :=
  .of_fast binary_wf (by decide +kernel)

theorem code402 : Laid false labels text 157401 ConLecheX86.Text.Version26.fn.pv_nparams 157441 :=
  .of_fast binary_wf (by decide +kernel)

theorem code403 : Laid false labels text 157441 ConLecheX86.Text.Version26.fn.pv_recs 157713 :=
  .of_fast binary_wf (by decide +kernel)

theorem code404 : Laid false labels text 157713 ConLecheX86.Text.Version26.fn.pv_tele 157760 :=
  .of_fast binary_wf (by decide +kernel)

theorem code405 : Laid false labels text 157760 ConLecheX86.Text.Version26.fn.pv_unsafe 157790 :=
  .of_fast binary_wf (by decide +kernel)

theorem code406 : Laid false labels text 157790 ConLecheX86.Text.Version26.fn.quick_defeq 158118 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
