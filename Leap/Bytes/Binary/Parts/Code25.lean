module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code25

The parts from 353 on, before 369, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code353 : Laid false labels text 113636 ConLecheX86.Text.Version9.fn.ps_lines.seg3 114711 :=
  .of_fast binary_wf (by decide +kernel)

theorem code354 : Laid false labels text 114711 ConLecheX86.Text.Version9.fn.ps_lines.seg4 115710 :=
  .of_fast binary_wf (by decide +kernel)

theorem code355 : Laid false labels text 115710 ConLecheX86.Text.Version9.fn.ps_lines.seg5 115789 :=
  .of_fast binary_wf (by decide +kernel)

theorem code356 : Laid false labels text 115789 ConLecheX86.Text.Version9.fn.ps_nat 116105 :=
  .of_fast binary_wf (by decide +kernel)

theorem code357 : Laid false labels text 116105 ConLecheX86.Text.Version9.fn.ps_skip_ws 116135 :=
  .of_fast binary_wf (by decide +kernel)

theorem code358 : Laid false labels text 116135 ConLecheX86.Text.Version9.fn.ps_str.seg0 117133 :=
  .of_fast binary_wf (by decide +kernel)

theorem code359 : Laid false labels text 117133 ConLecheX86.Text.Version9.fn.ps_str.seg1 117372 :=
  .of_fast binary_wf (by decide +kernel)

theorem code360 : Laid false labels text 117372 ConLecheX86.Text.Version9.fn.pv_alls 117451 :=
  .of_fast binary_wf (by decide +kernel)

theorem code361 : Laid false labels text 117451 ConLecheX86.Text.Version9.fn.pv_ctors 117695 :=
  .of_fast binary_wf (by decide +kernel)

theorem code362 : Laid false labels text 117695 ConLecheX86.Text.Version9.fn.pv_flags 117760 :=
  .of_fast binary_wf (by decide +kernel)

theorem code363 : Laid false labels text 117760 ConLecheX86.Text.Version9.fn.pv_flat 117929 :=
  .of_fast binary_wf (by decide +kernel)

theorem code364 : Laid false labels text 117929 ConLecheX86.Text.Version9.fn.pv_names_eq 117973 :=
  .of_fast binary_wf (by decide +kernel)

theorem code365 : Laid false labels text 117973 ConLecheX86.Text.Version9.fn.pv_nparams 118013 :=
  .of_fast binary_wf (by decide +kernel)

theorem code366 : Laid false labels text 118013 ConLecheX86.Text.Version9.fn.pv_recs 118285 :=
  .of_fast binary_wf (by decide +kernel)

theorem code367 : Laid false labels text 118285 ConLecheX86.Text.Version9.fn.pv_tele 118332 :=
  .of_fast binary_wf (by decide +kernel)

theorem code368 : Laid false labels text 118332 ConLecheX86.Text.Version9.fn.pv_unsafe 118362 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
