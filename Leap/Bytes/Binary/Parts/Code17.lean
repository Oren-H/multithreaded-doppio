module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code17

The parts from 229 on, before 243, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code229 : Laid false labels text 76238 ConLecheX86.Text.Version9.fn.byte_env 76927 :=
  .of_fast binary_wf (by decide +kernel)

theorem code230 : Laid false labels text 76927 ConLecheX86.Text.Version9.fn.byte_lit 77236 :=
  .of_fast binary_wf (by decide +kernel)

theorem code231 : Laid false labels text 77236 ConLecheX86.Text.Version9.fn.lit_shape_ok 77553 :=
  .of_fast binary_wf (by decide +kernel)

theorem code232 : Laid false labels text 77553 ConLecheX86.Text.Version9.fn.lps_eq 77588 :=
  .of_fast binary_wf (by decide +kernel)

theorem code233 : Laid false labels text 77588 ConLecheX86.Text.Version9.fn.lps_has 77615 :=
  .of_fast binary_wf (by decide +kernel)

theorem code234 : Laid false labels text 77615 ConLecheX86.Text.Version9.fn.lps_nodup 77660 :=
  .of_fast binary_wf (by decide +kernel)

theorem code235 : Laid false labels text 77660 ConLecheX86.Text.Version9.fn.lvl_equiv 77806 :=
  .of_fast binary_wf (by decide +kernel)

theorem code236 : Laid false labels text 77806 ConLecheX86.Text.Version9.fn.lvl_equiv_list 77912 :=
  .of_fast binary_wf (by decide +kernel)

theorem code237 : Laid false labels text 77912 ConLecheX86.Text.Version9.fn.lvl_leq.seg0 78794 :=
  .of_fast binary_wf (by decide +kernel)

theorem code238 : Laid false labels text 78794 ConLecheX86.Text.Version9.fn.lvl_leq.seg1 78922 :=
  .of_fast binary_wf (by decide +kernel)

theorem code239 : Laid false labels text 78922 ConLecheX86.Text.Version9.fn.lvl_leq_split 79328 :=
  .of_fast binary_wf (by decide +kernel)

theorem code240 : Laid false labels text 79328 ConLecheX86.Text.Version9.fn.lvl_simplify 79662 :=
  .of_fast binary_wf (by decide +kernel)

theorem code241 : Laid false labels text 79662 ConLecheX86.Text.Version9.fn.lvl_subst 79955 :=
  .of_fast binary_wf (by decide +kernel)

theorem code242 : Laid false labels text 79955 ConLecheX86.Text.Version9.fn.lvl_subst_m 80288 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
