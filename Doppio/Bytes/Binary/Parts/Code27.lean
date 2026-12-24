module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version26

/-!
# A text over the bytes of its section: Code27

The parts from 474 on, before 494, of the 537 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code474 : Laid false labels text 184836 ConLecheX86.Text.Version26.fn.wm_run.seg7 184863 :=
  .of_fast binary_wf (by decide +kernel)

theorem code475 : Laid false labels text 184863 ConLecheX86.Text.Version26.fn.wm_iota.seg0 185781 :=
  .of_fast binary_wf (by decide +kernel)

theorem code476 : Laid false labels text 185781 ConLecheX86.Text.Version26.fn.wm_iota.seg1 185867 :=
  .of_fast binary_wf (by decide +kernel)

theorem code477 : Laid false labels text 185867 ConLecheX86.Text.Version26.fn.wscoped 186270 :=
  .of_fast binary_wf (by decide +kernel)

theorem code478 : Laid false labels text 186270 ConLecheX86.Text.Version26.fn.cap_bvar_sweep 186317 :=
  .of_fast binary_wf (by decide +kernel)

theorem code479 : Laid false labels text 186317 ConLecheX86.Text.Version26.fn.cap_flush 186443 :=
  .of_fast binary_wf (by decide +kernel)

theorem code480 : Laid false labels text 186443 ConLecheX86.Text.Version26.fn.cap_promote.seg0 187154 :=
  .of_fast binary_wf (by decide +kernel)

theorem code481 : Laid false labels text 187154 ConLecheX86.Text.Version26.fn.cap_promote.seg1 188043 :=
  .of_fast binary_wf (by decide +kernel)

theorem code482 : Laid false labels text 188043 ConLecheX86.Text.Version26.fn.cap_promote.seg2 188464 :=
  .of_fast binary_wf (by decide +kernel)

theorem code483 : Laid false labels text 188464 ConLecheX86.Text.Version26.fn.cap_rehash.seg0 189456 :=
  .of_fast binary_wf (by decide +kernel)

theorem code484 : Laid false labels text 189456 ConLecheX86.Text.Version26.fn.cap_rehash.seg1 190146 :=
  .of_fast binary_wf (by decide +kernel)

theorem code485 : Laid false labels text 190146 ConLecheX86.Text.Version26.fn.cap_tiers 190282 :=
  .of_fast binary_wf (by decide +kernel)

theorem code486 : Laid false labels text 190282 ConLecheX86.Text.Version26.fn.lp_mark 190643 :=
  .of_fast binary_wf (by decide +kernel)

theorem code487 : Laid false labels text 190643 ConLecheX86.Text.Version26.fn.pa_let 190966 :=
  .of_fast binary_wf (by decide +kernel)

theorem code488 : Laid false labels text 190966 ConLecheX86.Text.Version26.fn.lm_get 191050 :=
  .of_fast binary_wf (by decide +kernel)

theorem code489 : Laid false labels text 191050 ConLecheX86.Text.Version26.fn.lm_put 191136 :=
  .of_fast binary_wf (by decide +kernel)

theorem code490 : Laid false labels text 191136 ConLecheX86.Text.Version26.fn.ps_pick 191162 :=
  .of_fast binary_wf (by decide +kernel)

theorem code491 : Laid false labels text 191162 ConLecheX86.Text.Version26.fn.ps_hex 191300 :=
  .of_fast binary_wf (by decide +kernel)

theorem code492 : Laid false labels text 191300 ConLecheX86.Text.Version26.fn.st_mk_bytelit 191350 :=
  .of_fast binary_wf (by decide +kernel)

theorem code493 : Laid false labels text 191350 ConLecheX86.Text.Version26.fn.sg_cert 191589 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
