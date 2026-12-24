module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version37

/-!
# A text over the bytes of its section: Code24

The parts from 474 on, before 487, of the 580 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code474 : Laid false labels text 186413 ConLecheX86.Text.Version37.fn.wm_run.seg5 187383 :=
  .of_fast binary_wf (by decide +kernel)

theorem code475 : Laid false labels text 187383 ConLecheX86.Text.Version37.fn.wm_run.seg6 188227 :=
  .of_fast binary_wf (by decide +kernel)

theorem code476 : Laid false labels text 188227 ConLecheX86.Text.Version37.fn.wm_run.seg7 188274 :=
  .of_fast binary_wf (by decide +kernel)

theorem code477 : Laid false labels text 188274 ConLecheX86.Text.Version37.fn.wm_iota.seg0 189192 :=
  .of_fast binary_wf (by decide +kernel)

theorem code478 : Laid false labels text 189192 ConLecheX86.Text.Version37.fn.wm_iota.seg1 189278 :=
  .of_fast binary_wf (by decide +kernel)

theorem code479 : Laid false labels text 189278 ConLecheX86.Text.Version37.fn.wscoped 189681 :=
  .of_fast binary_wf (by decide +kernel)

theorem code480 : Laid false labels text 189681 ConLecheX86.Text.Version37.fn.cap_bvar_sweep 189728 :=
  .of_fast binary_wf (by decide +kernel)

theorem code481 : Laid false labels text 189728 ConLecheX86.Text.Version37.fn.cap_flush 189854 :=
  .of_fast binary_wf (by decide +kernel)

theorem code482 : Laid false labels text 189854 ConLecheX86.Text.Version37.fn.cap_promote.seg0 190565 :=
  .of_fast binary_wf (by decide +kernel)

theorem code483 : Laid false labels text 190565 ConLecheX86.Text.Version37.fn.cap_promote.seg1 191443 :=
  .of_fast binary_wf (by decide +kernel)

theorem code484 : Laid false labels text 191443 ConLecheX86.Text.Version37.fn.cap_promote.seg2 191811 :=
  .of_fast binary_wf (by decide +kernel)

theorem code485 : Laid false labels text 191811 ConLecheX86.Text.Version37.fn.cap_rehash.seg0 192803 :=
  .of_fast binary_wf (by decide +kernel)

theorem code486 : Laid false labels text 192803 ConLecheX86.Text.Version37.fn.cap_rehash.seg1 193493 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
