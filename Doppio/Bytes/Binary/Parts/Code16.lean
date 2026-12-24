module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version26

/-!
# A text over the bytes of its section: Code16

The parts from 281 on, before 302, of the 537 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code281 : Laid false labels text 105494 ConLecheX86.Text.Version26.fn.nat_and 105638 :=
  .of_fast binary_wf (by decide +kernel)

theorem code282 : Laid false labels text 105638 ConLecheX86.Text.Version26.fn.nat_big.seg0 106512 :=
  .of_fast binary_wf (by decide +kernel)

theorem code283 : Laid false labels text 106512 ConLecheX86.Text.Version26.fn.nat_big.seg1 106575 :=
  .of_fast binary_wf (by decide +kernel)

theorem code284 : Laid false labels text 106575 ConLecheX86.Text.Version26.fn.nat_binop 107154 :=
  .of_fast binary_wf (by decide +kernel)

theorem code285 : Laid false labels text 107154 ConLecheX86.Text.Version26.fn.nat_cmp 107198 :=
  .of_fast binary_wf (by decide +kernel)

theorem code286 : Laid false labels text 107198 ConLecheX86.Text.Version26.fn.nat_divmod 107790 :=
  .of_fast binary_wf (by decide +kernel)

theorem code287 : Laid false labels text 107790 ConLecheX86.Text.Version26.fn.nat_from_dec 108027 :=
  .of_fast binary_wf (by decide +kernel)

theorem code288 : Laid false labels text 108027 ConLecheX86.Text.Version26.fn.nat_gcd_limbs 108225 :=
  .of_fast binary_wf (by decide +kernel)

theorem code289 : Laid false labels text 108225 ConLecheX86.Text.Version26.fn.nat_make 108275 :=
  .of_fast binary_wf (by decide +kernel)

theorem code290 : Laid false labels text 108275 ConLecheX86.Text.Version26.fn.nat_mul 108913 :=
  .of_fast binary_wf (by decide +kernel)

theorem code291 : Laid false labels text 108913 ConLecheX86.Text.Version26.fn.nat_mul1add 108990 :=
  .of_fast binary_wf (by decide +kernel)

theorem code292 : Laid false labels text 108990 ConLecheX86.Text.Version26.fn.nat_op_certify 109146 :=
  .of_fast binary_wf (by decide +kernel)

theorem code293 : Laid false labels text 109146 ConLecheX86.Text.Version26.fn.byte_op_certify 109508 :=
  .of_fast binary_wf (by decide +kernel)

theorem code294 : Laid false labels text 109508 ConLecheX86.Text.Version26.fn.nat_op_guard 109893 :=
  .of_fast binary_wf (by decide +kernel)

theorem code295 : Laid false labels text 109893 ConLecheX86.Text.Version26.fn.nat_or 110115 :=
  .of_fast binary_wf (by decide +kernel)

theorem code296 : Laid false labels text 110115 ConLecheX86.Text.Version26.fn.nat_pow_limbs 110342 :=
  .of_fast binary_wf (by decide +kernel)

theorem code297 : Laid false labels text 110342 ConLecheX86.Text.Version26.fn.nat_shape 110417 :=
  .of_fast binary_wf (by decide +kernel)

theorem code298 : Laid false labels text 110417 ConLecheX86.Text.Version26.fn.nat_shl 110614 :=
  .of_fast binary_wf (by decide +kernel)

theorem code299 : Laid false labels text 110614 ConLecheX86.Text.Version26.fn.nat_shr 110926 :=
  .of_fast binary_wf (by decide +kernel)

theorem code300 : Laid false labels text 110926 ConLecheX86.Text.Version26.fn.nat_sqr 111307 :=
  .of_fast binary_wf (by decide +kernel)

theorem code301 : Laid false labels text 111307 ConLecheX86.Text.Version26.fn.nat_sub 111580 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
