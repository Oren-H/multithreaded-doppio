module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code17

The parts from 252 on, before 265, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code252 : Laid false labels text 87274 ConLecheX86.Text.Version14.fn.lvl_subst 87567 :=
  .of_fast binary_wf (by decide +kernel)

theorem code253 : Laid false labels text 87567 ConLecheX86.Text.Version14.fn.lvl_subst_m 87900 :=
  .of_fast binary_wf (by decide +kernel)

theorem code254 : Laid false labels text 87900 ConLecheX86.Text.Version14.fn.lvl_zero_where_zero 88243 :=
  .of_fast binary_wf (by decide +kernel)

theorem code255 : Laid false labels text 88243 ConLecheX86.Text.Version14.fn.lvl_zeroness 88405 :=
  .of_fast binary_wf (by decide +kernel)

theorem code256 : Laid false labels text 88405 ConLecheX86.Text.Version14.fn.major_is_proof 88543 :=
  .of_fast binary_wf (by decide +kernel)

theorem code257 : Laid false labels text 88543 ConLecheX86.Text.Version14.fn.major_to_ctor 89420 :=
  .of_fast binary_wf (by decide +kernel)

theorem code258 : Laid false labels text 89420 ConLecheX86.Text.Version14.fn.mk_app_n 89507 :=
  .of_fast binary_wf (by decide +kernel)

theorem code259 : Laid false labels text 89507 ConLecheX86.Text.Version14.fn.nat_and 89575 :=
  .of_fast binary_wf (by decide +kernel)

theorem code260 : Laid false labels text 89575 ConLecheX86.Text.Version14.fn.nat_big.seg0 90433 :=
  .of_fast binary_wf (by decide +kernel)

theorem code261 : Laid false labels text 90433 ConLecheX86.Text.Version14.fn.nat_big.seg1 90466 :=
  .of_fast binary_wf (by decide +kernel)

theorem code262 : Laid false labels text 90466 ConLecheX86.Text.Version14.fn.nat_binop 91045 :=
  .of_fast binary_wf (by decide +kernel)

theorem code263 : Laid false labels text 91045 ConLecheX86.Text.Version14.fn.nat_cmp 91089 :=
  .of_fast binary_wf (by decide +kernel)

theorem code264 : Laid false labels text 91089 ConLecheX86.Text.Version14.fn.nat_divmod 91479 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
