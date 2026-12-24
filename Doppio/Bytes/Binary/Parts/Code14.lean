module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version37

/-!
# A text over the bytes of its section: Code14

The parts from 273 on, before 292, of the 580 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code273 : Laid false labels text 104994 ConLecheX86.Text.Version37.fn.major_is_proof 105132 :=
  .of_fast binary_wf (by decide +kernel)

theorem code274 : Laid false labels text 105132 ConLecheX86.Text.Version37.fn.major_to_ctor 106023 :=
  .of_fast binary_wf (by decide +kernel)

theorem code275 : Laid false labels text 106023 ConLecheX86.Text.Version37.fn.mk_app_n 106110 :=
  .of_fast binary_wf (by decide +kernel)

theorem code276 : Laid false labels text 106110 ConLecheX86.Text.Version37.fn.moved 106803 :=
  .of_fast binary_wf (by decide +kernel)

theorem code277 : Laid false labels text 106803 ConLecheX86.Text.Version37.fn.names_consts 107593 :=
  .of_fast binary_wf (by decide +kernel)

theorem code278 : Laid false labels text 107593 ConLecheX86.Text.Version37.fn.names_pass 107710 :=
  .of_fast binary_wf (by decide +kernel)

theorem code279 : Laid false labels text 107710 ConLecheX86.Text.Version37.fn.names_first 108018 :=
  .of_fast binary_wf (by decide +kernel)

theorem code280 : Laid false labels text 108018 ConLecheX86.Text.Version37.fn.check_constant_val 108351 :=
  .of_fast binary_wf (by decide +kernel)

theorem code281 : Laid false labels text 108351 ConLecheX86.Text.Version37.fn.pa_lparam 108649 :=
  .of_fast binary_wf (by decide +kernel)

theorem code282 : Laid false labels text 108649 ConLecheX86.Text.Version37.fn.nat_and 108793 :=
  .of_fast binary_wf (by decide +kernel)

theorem code283 : Laid false labels text 108793 ConLecheX86.Text.Version37.fn.nat_big.seg0 109667 :=
  .of_fast binary_wf (by decide +kernel)

theorem code284 : Laid false labels text 109667 ConLecheX86.Text.Version37.fn.nat_big.seg1 109730 :=
  .of_fast binary_wf (by decide +kernel)

theorem code285 : Laid false labels text 109730 ConLecheX86.Text.Version37.fn.nat_binop 110309 :=
  .of_fast binary_wf (by decide +kernel)

theorem code286 : Laid false labels text 110309 ConLecheX86.Text.Version37.fn.nat_cmp 110353 :=
  .of_fast binary_wf (by decide +kernel)

theorem code287 : Laid false labels text 110353 ConLecheX86.Text.Version37.fn.nat_divmod 110945 :=
  .of_fast binary_wf (by decide +kernel)

theorem code288 : Laid false labels text 110945 ConLecheX86.Text.Version37.fn.nat_from_dec 111182 :=
  .of_fast binary_wf (by decide +kernel)

theorem code289 : Laid false labels text 111182 ConLecheX86.Text.Version37.fn.nat_gcd_limbs 111380 :=
  .of_fast binary_wf (by decide +kernel)

theorem code290 : Laid false labels text 111380 ConLecheX86.Text.Version37.fn.nat_make 111430 :=
  .of_fast binary_wf (by decide +kernel)

theorem code291 : Laid false labels text 111430 ConLecheX86.Text.Version37.fn.nat_mul 112068 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
