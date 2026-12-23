module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code10

The parts from 159 on, before 177, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code159 : Laid false labels text 51530 ConLecheX86.Text.Version14.fn.ib_replace_fvars.seg0 52275 :=
  .of_fast binary_wf (by decide +kernel)

theorem code160 : Laid false labels text 52275 ConLecheX86.Text.Version14.fn.ib_replace_fvars.seg1 52314 :=
  .of_fast binary_wf (by decide +kernel)

theorem code161 : Laid false labels text 52314 ConLecheX86.Text.Version14.fn.ib_rule_binds 52341 :=
  .of_fast binary_wf (by decide +kernel)

theorem code162 : Laid false labels text 52341 ConLecheX86.Text.Version14.fn.ib_rule_out_all 52526 :=
  .of_fast binary_wf (by decide +kernel)

theorem code163 : Laid false labels text 52526 ConLecheX86.Text.Version14.fn.ib_rule_reads 52721 :=
  .of_fast binary_wf (by decide +kernel)

theorem code164 : Laid false labels text 52721 ConLecheX86.Text.Version14.fn.ib_stream_closed 52798 :=
  .of_fast binary_wf (by decide +kernel)

theorem code165 : Laid false labels text 52798 ConLecheX86.Text.Version14.fn.ib_stream_k_check 52927 :=
  .of_fast binary_wf (by decide +kernel)

theorem code166 : Laid false labels text 52927 ConLecheX86.Text.Version14.fn.ib_stream_nested_ok 53343 :=
  .of_fast binary_wf (by decide +kernel)

theorem code167 : Laid false labels text 53343 ConLecheX86.Text.Version14.fn.ib_stream_recs_check 53497 :=
  .of_fast binary_wf (by decide +kernel)

theorem code168 : Laid false labels text 53497 ConLecheX86.Text.Version14.fn.ib_stream_rules_check 53723 :=
  .of_fast binary_wf (by decide +kernel)

theorem code169 : Laid false labels text 53723 ConLecheX86.Text.Version14.fn.ib_stream_rules_shape 53786 :=
  .of_fast binary_wf (by decide +kernel)

theorem code170 : Laid false labels text 53786 ConLecheX86.Text.Version14.fn.ib_strip_pis 53946 :=
  .of_fast binary_wf (by decide +kernel)

theorem code171 : Laid false labels text 53946 ConLecheX86.Text.Version14.fn.ib_struct_ctor_resid 54128 :=
  .of_fast binary_wf (by decide +kernel)

theorem code172 : Laid false labels text 54128 ConLecheX86.Text.Version14.fn.ib_struct_proj_bodies 54379 :=
  .of_fast binary_wf (by decide +kernel)

theorem code173 : Laid false labels text 54379 ConLecheX86.Text.Version14.fn.ib_struct_used_later 54422 :=
  .of_fast binary_wf (by decide +kernel)

theorem code174 : Laid false labels text 54422 ConLecheX86.Text.Version14.fn.ib_target_abs 54916 :=
  .of_fast binary_wf (by decide +kernel)

theorem code175 : Laid false labels text 54916 ConLecheX86.Text.Version14.fn.ib_target_class_match 55086 :=
  .of_fast binary_wf (by decide +kernel)

theorem code176 : Laid false labels text 55086 ConLecheX86.Text.Version14.fn.ib_target_k53 55860 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
