module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code18

The parts from 265 on, before 291, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code265 : Laid false labels text 91479 ConLecheX86.Text.Version14.fn.nat_from_dec 91716 :=
  .of_fast binary_wf (by decide +kernel)

theorem code266 : Laid false labels text 91716 ConLecheX86.Text.Version14.fn.nat_gcd_limbs 91914 :=
  .of_fast binary_wf (by decide +kernel)

theorem code267 : Laid false labels text 91914 ConLecheX86.Text.Version14.fn.nat_make 91964 :=
  .of_fast binary_wf (by decide +kernel)

theorem code268 : Laid false labels text 91964 ConLecheX86.Text.Version14.fn.nat_mul 92197 :=
  .of_fast binary_wf (by decide +kernel)

theorem code269 : Laid false labels text 92197 ConLecheX86.Text.Version14.fn.nat_mul1add 92274 :=
  .of_fast binary_wf (by decide +kernel)

theorem code270 : Laid false labels text 92274 ConLecheX86.Text.Version14.fn.nat_op_certify 92430 :=
  .of_fast binary_wf (by decide +kernel)

theorem code271 : Laid false labels text 92430 ConLecheX86.Text.Version14.fn.byte_op_certify 92792 :=
  .of_fast binary_wf (by decide +kernel)

theorem code272 : Laid false labels text 92792 ConLecheX86.Text.Version14.fn.nat_op_guard 93177 :=
  .of_fast binary_wf (by decide +kernel)

theorem code273 : Laid false labels text 93177 ConLecheX86.Text.Version14.fn.nat_or 93250 :=
  .of_fast binary_wf (by decide +kernel)

theorem code274 : Laid false labels text 93250 ConLecheX86.Text.Version14.fn.nat_pow_limbs 93471 :=
  .of_fast binary_wf (by decide +kernel)

theorem code275 : Laid false labels text 93471 ConLecheX86.Text.Version14.fn.nat_shape 93546 :=
  .of_fast binary_wf (by decide +kernel)

theorem code276 : Laid false labels text 93546 ConLecheX86.Text.Version14.fn.nat_shl 93743 :=
  .of_fast binary_wf (by decide +kernel)

theorem code277 : Laid false labels text 93743 ConLecheX86.Text.Version14.fn.nat_shr 93914 :=
  .of_fast binary_wf (by decide +kernel)

theorem code278 : Laid false labels text 93914 ConLecheX86.Text.Version14.fn.nat_sub 94007 :=
  .of_fast binary_wf (by decide +kernel)

theorem code279 : Laid false labels text 94007 ConLecheX86.Text.Version14.fn.nat_succ 94235 :=
  .of_fast binary_wf (by decide +kernel)

theorem code280 : Laid false labels text 94235 ConLecheX86.Text.Version14.fn.nat_view 94280 :=
  .of_fast binary_wf (by decide +kernel)

theorem code281 : Laid false labels text 94280 ConLecheX86.Text.Version14.fn.nat_xor 94371 :=
  .of_fast binary_wf (by decide +kernel)

theorem code282 : Laid false labels text 94371 ConLecheX86.Text.Version14.fn.of_reduce_ax_ok 94580 :=
  .of_fast binary_wf (by decide +kernel)

theorem code283 : Laid false labels text 94580 ConLecheX86.Text.Version14.fn.ovl_pop_to 94678 :=
  .of_fast binary_wf (by decide +kernel)

theorem code284 : Laid false labels text 94678 ConLecheX86.Text.Version14.fn.ovl_push 94892 :=
  .of_fast binary_wf (by decide +kernel)

theorem code285 : Laid false labels text 94892 ConLecheX86.Text.Version14.fn.pa_app 94994 :=
  .of_fast binary_wf (by decide +kernel)

theorem code286 : Laid false labels text 94994 ConLecheX86.Text.Version14.fn.pa_bvar 95068 :=
  .of_fast binary_wf (by decide +kernel)

theorem code287 : Laid false labels text 95068 ConLecheX86.Text.Version14.fn.pa_const 95237 :=
  .of_fast binary_wf (by decide +kernel)

theorem code288 : Laid false labels text 95237 ConLecheX86.Text.Version14.fn.pa_decl 95729 :=
  .of_fast binary_wf (by decide +kernel)

theorem code289 : Laid false labels text 95729 ConLecheX86.Text.Version14.fn.pa_ind 95798 :=
  .of_fast binary_wf (by decide +kernel)

theorem code290 : Laid false labels text 95798 ConLecheX86.Text.Version14.fn.pa_ind_build 96553 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
