module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code18

The parts from 243 on, before 256, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code243 : Laid false labels text 80288 ConLecheX86.Text.Version9.fn.lvl_zero_where_zero 80631 :=
  .of_fast binary_wf (by decide +kernel)

theorem code244 : Laid false labels text 80631 ConLecheX86.Text.Version9.fn.lvl_zeroness 80793 :=
  .of_fast binary_wf (by decide +kernel)

theorem code245 : Laid false labels text 80793 ConLecheX86.Text.Version9.fn.major_is_proof 80931 :=
  .of_fast binary_wf (by decide +kernel)

theorem code246 : Laid false labels text 80931 ConLecheX86.Text.Version9.fn.major_to_ctor 81808 :=
  .of_fast binary_wf (by decide +kernel)

theorem code247 : Laid false labels text 81808 ConLecheX86.Text.Version9.fn.mk_app_n 81895 :=
  .of_fast binary_wf (by decide +kernel)

theorem code248 : Laid false labels text 81895 ConLecheX86.Text.Version9.fn.nat_and 81963 :=
  .of_fast binary_wf (by decide +kernel)

theorem code249 : Laid false labels text 81963 ConLecheX86.Text.Version9.fn.nat_big.seg0 82821 :=
  .of_fast binary_wf (by decide +kernel)

theorem code250 : Laid false labels text 82821 ConLecheX86.Text.Version9.fn.nat_big.seg1 82854 :=
  .of_fast binary_wf (by decide +kernel)

theorem code251 : Laid false labels text 82854 ConLecheX86.Text.Version9.fn.nat_binop 83433 :=
  .of_fast binary_wf (by decide +kernel)

theorem code252 : Laid false labels text 83433 ConLecheX86.Text.Version9.fn.nat_cmp 83477 :=
  .of_fast binary_wf (by decide +kernel)

theorem code253 : Laid false labels text 83477 ConLecheX86.Text.Version9.fn.nat_divmod 83824 :=
  .of_fast binary_wf (by decide +kernel)

theorem code254 : Laid false labels text 83824 ConLecheX86.Text.Version9.fn.nat_from_dec 84061 :=
  .of_fast binary_wf (by decide +kernel)

theorem code255 : Laid false labels text 84061 ConLecheX86.Text.Version9.fn.nat_gcd_limbs 84259 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
