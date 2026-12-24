module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version37

/-!
# A text over the bytes of its section: Code20

The parts from 391 on, before 415, of the 580 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code391 : Laid false labels text 155603 ConLecheX86.Text.Version37.fn.ps_plain.seg14 156753 :=
  .of_fast binary_wf (by decide +kernel)

theorem code392 : Laid false labels text 156753 ConLecheX86.Text.Version37.fn.ps_plain.seg15 157895 :=
  .of_fast binary_wf (by decide +kernel)

theorem code393 : Laid false labels text 157895 ConLecheX86.Text.Version37.fn.ps_plain.seg16 158372 :=
  .of_fast binary_wf (by decide +kernel)

theorem code394 : Laid false labels text 158372 ConLecheX86.Text.Version37.fn.ps_nat 158688 :=
  .of_fast binary_wf (by decide +kernel)

theorem code395 : Laid false labels text 158688 ConLecheX86.Text.Version37.fn.ps_skip_ws 158718 :=
  .of_fast binary_wf (by decide +kernel)

theorem code396 : Laid false labels text 158718 ConLecheX86.Text.Version37.fn.ps_str.seg0 159716 :=
  .of_fast binary_wf (by decide +kernel)

theorem code397 : Laid false labels text 159716 ConLecheX86.Text.Version37.fn.ps_str.seg1 159955 :=
  .of_fast binary_wf (by decide +kernel)

theorem code398 : Laid false labels text 159955 ConLecheX86.Text.Version37.fn.pv_alls 160034 :=
  .of_fast binary_wf (by decide +kernel)

theorem code399 : Laid false labels text 160034 ConLecheX86.Text.Version37.fn.pv_ctors 160278 :=
  .of_fast binary_wf (by decide +kernel)

theorem code400 : Laid false labels text 160278 ConLecheX86.Text.Version37.fn.pv_flags 160343 :=
  .of_fast binary_wf (by decide +kernel)

theorem code401 : Laid false labels text 160343 ConLecheX86.Text.Version37.fn.pv_flat 160512 :=
  .of_fast binary_wf (by decide +kernel)

theorem code402 : Laid false labels text 160512 ConLecheX86.Text.Version37.fn.pv_names_eq 160556 :=
  .of_fast binary_wf (by decide +kernel)

theorem code403 : Laid false labels text 160556 ConLecheX86.Text.Version37.fn.pv_nparams 160596 :=
  .of_fast binary_wf (by decide +kernel)

theorem code404 : Laid false labels text 160596 ConLecheX86.Text.Version37.fn.pv_recs 160868 :=
  .of_fast binary_wf (by decide +kernel)

theorem code405 : Laid false labels text 160868 ConLecheX86.Text.Version37.fn.pv_tele 160915 :=
  .of_fast binary_wf (by decide +kernel)

theorem code406 : Laid false labels text 160915 ConLecheX86.Text.Version37.fn.pv_unsafe 160945 :=
  .of_fast binary_wf (by decide +kernel)

theorem code407 : Laid false labels text 160945 ConLecheX86.Text.Version37.fn.quick_defeq 161273 :=
  .of_fast binary_wf (by decide +kernel)

theorem code408 : Laid false labels text 161273 ConLecheX86.Text.Version37.fn.quot_form_ok 161446 :=
  .of_fast binary_wf (by decide +kernel)

theorem code409 : Laid false labels text 161446 ConLecheX86.Text.Version37.fn.quot_pin_hit 161694 :=
  .of_fast binary_wf (by decide +kernel)

theorem code410 : Laid false labels text 161694 ConLecheX86.Text.Version37.fn.quot_preds_ok 161817 :=
  .of_fast binary_wf (by decide +kernel)

theorem code411 : Laid false labels text 161817 ConLecheX86.Text.Version37.fn.rec_eta_cert 162074 :=
  .of_fast binary_wf (by decide +kernel)

theorem code412 : Laid false labels text 162074 ConLecheX86.Text.Version37.fn.rec_eta_tele 162296 :=
  .of_fast binary_wf (by decide +kernel)

theorem code413 : Laid false labels text 162296 ConLecheX86.Text.Version37.fn.reduce_nat 162685 :=
  .of_fast binary_wf (by decide +kernel)

theorem code414 : Laid false labels text 162685 ConLecheX86.Text.Version37.fn.reduce_byte 162959 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
