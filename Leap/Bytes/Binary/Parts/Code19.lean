module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code19

The parts from 256 on, before 280, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code256 : Laid false labels text 84259 ConLecheX86.Text.Version9.fn.nat_make 84309 :=
  .of_fast binary_wf (by decide +kernel)

theorem code257 : Laid false labels text 84309 ConLecheX86.Text.Version9.fn.nat_mul 84435 :=
  .of_fast binary_wf (by decide +kernel)

theorem code258 : Laid false labels text 84435 ConLecheX86.Text.Version9.fn.nat_mul1add 84512 :=
  .of_fast binary_wf (by decide +kernel)

theorem code259 : Laid false labels text 84512 ConLecheX86.Text.Version9.fn.nat_op_certify 84668 :=
  .of_fast binary_wf (by decide +kernel)

theorem code260 : Laid false labels text 84668 ConLecheX86.Text.Version9.fn.byte_op_certify 85030 :=
  .of_fast binary_wf (by decide +kernel)

theorem code261 : Laid false labels text 85030 ConLecheX86.Text.Version9.fn.nat_op_guard 85415 :=
  .of_fast binary_wf (by decide +kernel)

theorem code262 : Laid false labels text 85415 ConLecheX86.Text.Version9.fn.nat_or 85488 :=
  .of_fast binary_wf (by decide +kernel)

theorem code263 : Laid false labels text 85488 ConLecheX86.Text.Version9.fn.nat_pow_limbs 85709 :=
  .of_fast binary_wf (by decide +kernel)

theorem code264 : Laid false labels text 85709 ConLecheX86.Text.Version9.fn.nat_shape 85784 :=
  .of_fast binary_wf (by decide +kernel)

theorem code265 : Laid false labels text 85784 ConLecheX86.Text.Version9.fn.nat_shl 85981 :=
  .of_fast binary_wf (by decide +kernel)

theorem code266 : Laid false labels text 85981 ConLecheX86.Text.Version9.fn.nat_shr 86152 :=
  .of_fast binary_wf (by decide +kernel)

theorem code267 : Laid false labels text 86152 ConLecheX86.Text.Version9.fn.nat_sub 86245 :=
  .of_fast binary_wf (by decide +kernel)

theorem code268 : Laid false labels text 86245 ConLecheX86.Text.Version9.fn.nat_succ 86473 :=
  .of_fast binary_wf (by decide +kernel)

theorem code269 : Laid false labels text 86473 ConLecheX86.Text.Version9.fn.nat_view 86518 :=
  .of_fast binary_wf (by decide +kernel)

theorem code270 : Laid false labels text 86518 ConLecheX86.Text.Version9.fn.nat_xor 86609 :=
  .of_fast binary_wf (by decide +kernel)

theorem code271 : Laid false labels text 86609 ConLecheX86.Text.Version9.fn.of_reduce_ax_ok 86818 :=
  .of_fast binary_wf (by decide +kernel)

theorem code272 : Laid false labels text 86818 ConLecheX86.Text.Version9.fn.ovl_pop_to 86916 :=
  .of_fast binary_wf (by decide +kernel)

theorem code273 : Laid false labels text 86916 ConLecheX86.Text.Version9.fn.ovl_push 87130 :=
  .of_fast binary_wf (by decide +kernel)

theorem code274 : Laid false labels text 87130 ConLecheX86.Text.Version9.fn.pa_app 87232 :=
  .of_fast binary_wf (by decide +kernel)

theorem code275 : Laid false labels text 87232 ConLecheX86.Text.Version9.fn.pa_bvar 87306 :=
  .of_fast binary_wf (by decide +kernel)

theorem code276 : Laid false labels text 87306 ConLecheX86.Text.Version9.fn.pa_const 87475 :=
  .of_fast binary_wf (by decide +kernel)

theorem code277 : Laid false labels text 87475 ConLecheX86.Text.Version9.fn.pa_decl 87967 :=
  .of_fast binary_wf (by decide +kernel)

theorem code278 : Laid false labels text 87967 ConLecheX86.Text.Version9.fn.pa_ind 88036 :=
  .of_fast binary_wf (by decide +kernel)

theorem code279 : Laid false labels text 88036 ConLecheX86.Text.Version9.fn.pa_ind_build 88791 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
