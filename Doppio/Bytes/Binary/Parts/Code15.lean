module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version37

/-!
# A text over the bytes of its section: Code15

The parts from 292 on, before 328, of the 580 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code292 : Laid false labels text 112068 ConLecheX86.Text.Version37.fn.nat_mul1add 112145 :=
  .of_fast binary_wf (by decide +kernel)

theorem code293 : Laid false labels text 112145 ConLecheX86.Text.Version37.fn.nat_op_certify 112301 :=
  .of_fast binary_wf (by decide +kernel)

theorem code294 : Laid false labels text 112301 ConLecheX86.Text.Version37.fn.byte_op_certify 112663 :=
  .of_fast binary_wf (by decide +kernel)

theorem code295 : Laid false labels text 112663 ConLecheX86.Text.Version37.fn.nat_op_guard 113048 :=
  .of_fast binary_wf (by decide +kernel)

theorem code296 : Laid false labels text 113048 ConLecheX86.Text.Version37.fn.nat_or 113270 :=
  .of_fast binary_wf (by decide +kernel)

theorem code297 : Laid false labels text 113270 ConLecheX86.Text.Version37.fn.nat_pow_limbs 113497 :=
  .of_fast binary_wf (by decide +kernel)

theorem code298 : Laid false labels text 113497 ConLecheX86.Text.Version37.fn.nat_shape 113572 :=
  .of_fast binary_wf (by decide +kernel)

theorem code299 : Laid false labels text 113572 ConLecheX86.Text.Version37.fn.nat_shl 113769 :=
  .of_fast binary_wf (by decide +kernel)

theorem code300 : Laid false labels text 113769 ConLecheX86.Text.Version37.fn.nat_shr 114081 :=
  .of_fast binary_wf (by decide +kernel)

theorem code301 : Laid false labels text 114081 ConLecheX86.Text.Version37.fn.nat_sqr 114462 :=
  .of_fast binary_wf (by decide +kernel)

theorem code302 : Laid false labels text 114462 ConLecheX86.Text.Version37.fn.nat_sub 114735 :=
  .of_fast binary_wf (by decide +kernel)

theorem code303 : Laid false labels text 114735 ConLecheX86.Text.Version37.fn.nat_succ 114963 :=
  .of_fast binary_wf (by decide +kernel)

theorem code304 : Laid false labels text 114963 ConLecheX86.Text.Version37.fn.nat_view 115008 :=
  .of_fast binary_wf (by decide +kernel)

theorem code305 : Laid false labels text 115008 ConLecheX86.Text.Version37.fn.nat_xor 115248 :=
  .of_fast binary_wf (by decide +kernel)

theorem code306 : Laid false labels text 115248 ConLecheX86.Text.Version37.fn.of_reduce_ax_ok 115457 :=
  .of_fast binary_wf (by decide +kernel)

theorem code307 : Laid false labels text 115457 ConLecheX86.Text.Version37.fn.ovl_pop_to 115574 :=
  .of_fast binary_wf (by decide +kernel)

theorem code308 : Laid false labels text 115574 ConLecheX86.Text.Version37.fn.ovl_push 115824 :=
  .of_fast binary_wf (by decide +kernel)

theorem code309 : Laid false labels text 115824 ConLecheX86.Text.Version37.fn.pa_app 116027 :=
  .of_fast binary_wf (by decide +kernel)

theorem code310 : Laid false labels text 116027 ConLecheX86.Text.Version37.fn.pa_bvar 116128 :=
  .of_fast binary_wf (by decide +kernel)

theorem code311 : Laid false labels text 116128 ConLecheX86.Text.Version37.fn.pa_const 116384 :=
  .of_fast binary_wf (by decide +kernel)

theorem code312 : Laid false labels text 116384 ConLecheX86.Text.Version37.fn.pa_ind 116453 :=
  .of_fast binary_wf (by decide +kernel)

theorem code313 : Laid false labels text 116453 ConLecheX86.Text.Version37.fn.pa_ind_build 117208 :=
  .of_fast binary_wf (by decide +kernel)

theorem code314 : Laid false labels text 117208 ConLecheX86.Text.Version37.fn.pa_ind_res 117810 :=
  .of_fast binary_wf (by decide +kernel)

theorem code315 : Laid false labels text 117810 ConLecheX86.Text.Version37.fn.pa_lam 118013 :=
  .of_fast binary_wf (by decide +kernel)

theorem code316 : Laid false labels text 118013 ConLecheX86.Text.Version37.fn.pa_limax 118216 :=
  .of_fast binary_wf (by decide +kernel)

theorem code317 : Laid false labels text 118216 ConLecheX86.Text.Version37.fn.pa_lmax 118419 :=
  .of_fast binary_wf (by decide +kernel)

theorem code318 : Laid false labels text 118419 ConLecheX86.Text.Version37.fn.pa_lps 118608 :=
  .of_fast binary_wf (by decide +kernel)

theorem code319 : Laid false labels text 118608 ConLecheX86.Text.Version37.fn.pa_lsucc 118760 :=
  .of_fast binary_wf (by decide +kernel)

theorem code320 : Laid false labels text 118760 ConLecheX86.Text.Version37.fn.pa_natval 118958 :=
  .of_fast binary_wf (by decide +kernel)

theorem code321 : Laid false labels text 118958 ConLecheX86.Text.Version37.fn.pa_nnum 119059 :=
  .of_fast binary_wf (by decide +kernel)

theorem code322 : Laid false labels text 119059 ConLecheX86.Text.Version37.fn.pa_nstr 119183 :=
  .of_fast binary_wf (by decide +kernel)

theorem code323 : Laid false labels text 119183 ConLecheX86.Text.Version37.fn.pa_pi 119386 :=
  .of_fast binary_wf (by decide +kernel)

theorem code324 : Laid false labels text 119386 ConLecheX86.Text.Version37.fn.pa_proj 119582 :=
  .of_fast binary_wf (by decide +kernel)

theorem code325 : Laid false labels text 119582 ConLecheX86.Text.Version37.fn.pa_push 119643 :=
  .of_fast binary_wf (by decide +kernel)

theorem code326 : Laid false labels text 119643 ConLecheX86.Text.Version37.fn.pa_rlist 119700 :=
  .of_fast binary_wf (by decide +kernel)

theorem code327 : Laid false labels text 119700 ConLecheX86.Text.Version37.fn.pa_sort 119859 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
