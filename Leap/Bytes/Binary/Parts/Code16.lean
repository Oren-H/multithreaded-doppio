module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code16

The parts from 235 on, before 252, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code235 : Laid false labels text 82230 ConLecheX86.Text.Version14.fn.leqv_put 82293 :=
  .of_fast binary_wf (by decide +kernel)

theorem code236 : Laid false labels text 82293 ConLecheX86.Text.Version14.fn.lift_loose.seg0 83128 :=
  .of_fast binary_wf (by decide +kernel)

theorem code237 : Laid false labels text 83128 ConLecheX86.Text.Version14.fn.lift_loose.seg1 83246 :=
  .of_fast binary_wf (by decide +kernel)

theorem code238 : Laid false labels text 83246 ConLecheX86.Text.Version14.fn.lit_major_to_ctor 83499 :=
  .of_fast binary_wf (by decide +kernel)

theorem code239 : Laid false labels text 83499 ConLecheX86.Text.Version14.fn.lit_ok 83850 :=
  .of_fast binary_wf (by decide +kernel)

theorem code240 : Laid false labels text 83850 ConLecheX86.Text.Version14.fn.byte_env 84539 :=
  .of_fast binary_wf (by decide +kernel)

theorem code241 : Laid false labels text 84539 ConLecheX86.Text.Version14.fn.byte_lit 84848 :=
  .of_fast binary_wf (by decide +kernel)

theorem code242 : Laid false labels text 84848 ConLecheX86.Text.Version14.fn.lit_shape_ok 85165 :=
  .of_fast binary_wf (by decide +kernel)

theorem code243 : Laid false labels text 85165 ConLecheX86.Text.Version14.fn.lps_eq 85200 :=
  .of_fast binary_wf (by decide +kernel)

theorem code244 : Laid false labels text 85200 ConLecheX86.Text.Version14.fn.lps_has 85227 :=
  .of_fast binary_wf (by decide +kernel)

theorem code245 : Laid false labels text 85227 ConLecheX86.Text.Version14.fn.lps_nodup 85272 :=
  .of_fast binary_wf (by decide +kernel)

theorem code246 : Laid false labels text 85272 ConLecheX86.Text.Version14.fn.lvl_equiv 85418 :=
  .of_fast binary_wf (by decide +kernel)

theorem code247 : Laid false labels text 85418 ConLecheX86.Text.Version14.fn.lvl_equiv_list 85524 :=
  .of_fast binary_wf (by decide +kernel)

theorem code248 : Laid false labels text 85524 ConLecheX86.Text.Version14.fn.lvl_leq.seg0 86406 :=
  .of_fast binary_wf (by decide +kernel)

theorem code249 : Laid false labels text 86406 ConLecheX86.Text.Version14.fn.lvl_leq.seg1 86534 :=
  .of_fast binary_wf (by decide +kernel)

theorem code250 : Laid false labels text 86534 ConLecheX86.Text.Version14.fn.lvl_leq_split 86940 :=
  .of_fast binary_wf (by decide +kernel)

theorem code251 : Laid false labels text 86940 ConLecheX86.Text.Version14.fn.lvl_simplify 87274 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
