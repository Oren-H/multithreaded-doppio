module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version26

/-!
# A text over the bytes of its section: Code17

The parts from 302 on, before 332, of the 537 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code302 : Laid false labels text 111580 ConLecheX86.Text.Version26.fn.nat_succ 111808 :=
  .of_fast binary_wf (by decide +kernel)

theorem code303 : Laid false labels text 111808 ConLecheX86.Text.Version26.fn.nat_view 111853 :=
  .of_fast binary_wf (by decide +kernel)

theorem code304 : Laid false labels text 111853 ConLecheX86.Text.Version26.fn.nat_xor 112093 :=
  .of_fast binary_wf (by decide +kernel)

theorem code305 : Laid false labels text 112093 ConLecheX86.Text.Version26.fn.of_reduce_ax_ok 112302 :=
  .of_fast binary_wf (by decide +kernel)

theorem code306 : Laid false labels text 112302 ConLecheX86.Text.Version26.fn.ovl_pop_to 112419 :=
  .of_fast binary_wf (by decide +kernel)

theorem code307 : Laid false labels text 112419 ConLecheX86.Text.Version26.fn.ovl_push 112669 :=
  .of_fast binary_wf (by decide +kernel)

theorem code308 : Laid false labels text 112669 ConLecheX86.Text.Version26.fn.pa_app 112872 :=
  .of_fast binary_wf (by decide +kernel)

theorem code309 : Laid false labels text 112872 ConLecheX86.Text.Version26.fn.pa_bvar 112973 :=
  .of_fast binary_wf (by decide +kernel)

theorem code310 : Laid false labels text 112973 ConLecheX86.Text.Version26.fn.pa_const 113229 :=
  .of_fast binary_wf (by decide +kernel)

theorem code311 : Laid false labels text 113229 ConLecheX86.Text.Version26.fn.pa_ind 113298 :=
  .of_fast binary_wf (by decide +kernel)

theorem code312 : Laid false labels text 113298 ConLecheX86.Text.Version26.fn.pa_ind_build 114053 :=
  .of_fast binary_wf (by decide +kernel)

theorem code313 : Laid false labels text 114053 ConLecheX86.Text.Version26.fn.pa_ind_res 114655 :=
  .of_fast binary_wf (by decide +kernel)

theorem code314 : Laid false labels text 114655 ConLecheX86.Text.Version26.fn.pa_lam 114858 :=
  .of_fast binary_wf (by decide +kernel)

theorem code315 : Laid false labels text 114858 ConLecheX86.Text.Version26.fn.pa_limax 115061 :=
  .of_fast binary_wf (by decide +kernel)

theorem code316 : Laid false labels text 115061 ConLecheX86.Text.Version26.fn.pa_lmax 115264 :=
  .of_fast binary_wf (by decide +kernel)

theorem code317 : Laid false labels text 115264 ConLecheX86.Text.Version26.fn.pa_lps 115453 :=
  .of_fast binary_wf (by decide +kernel)

theorem code318 : Laid false labels text 115453 ConLecheX86.Text.Version26.fn.pa_lsucc 115605 :=
  .of_fast binary_wf (by decide +kernel)

theorem code319 : Laid false labels text 115605 ConLecheX86.Text.Version26.fn.pa_natval 115803 :=
  .of_fast binary_wf (by decide +kernel)

theorem code320 : Laid false labels text 115803 ConLecheX86.Text.Version26.fn.pa_nnum 115904 :=
  .of_fast binary_wf (by decide +kernel)

theorem code321 : Laid false labels text 115904 ConLecheX86.Text.Version26.fn.pa_nstr 116028 :=
  .of_fast binary_wf (by decide +kernel)

theorem code322 : Laid false labels text 116028 ConLecheX86.Text.Version26.fn.pa_pi 116231 :=
  .of_fast binary_wf (by decide +kernel)

theorem code323 : Laid false labels text 116231 ConLecheX86.Text.Version26.fn.pa_proj 116427 :=
  .of_fast binary_wf (by decide +kernel)

theorem code324 : Laid false labels text 116427 ConLecheX86.Text.Version26.fn.pa_push 116488 :=
  .of_fast binary_wf (by decide +kernel)

theorem code325 : Laid false labels text 116488 ConLecheX86.Text.Version26.fn.pa_rlist 116545 :=
  .of_fast binary_wf (by decide +kernel)

theorem code326 : Laid false labels text 116545 ConLecheX86.Text.Version26.fn.pa_sort 116704 :=
  .of_fast binary_wf (by decide +kernel)

theorem code327 : Laid false labels text 116704 ConLecheX86.Text.Version26.fn.pa_strval 116821 :=
  .of_fast binary_wf (by decide +kernel)

theorem code328 : Laid false labels text 116821 ConLecheX86.Text.Version26.fn.pf_nat 117165 :=
  .of_fast binary_wf (by decide +kernel)

theorem code329 : Laid false labels text 117165 ConLecheX86.Text.Version26.fn.pg_ind 117335 :=
  .of_fast binary_wf (by decide +kernel)

theorem code330 : Laid false labels text 117335 ConLecheX86.Text.Version26.fn.pg_line.seg0 118594 :=
  .of_fast binary_wf (by decide +kernel)

theorem code331 : Laid false labels text 118594 ConLecheX86.Text.Version26.fn.pg_line.seg1 119760 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
