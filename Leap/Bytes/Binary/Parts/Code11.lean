module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code11

The parts from 153 on, before 170, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code153 : Laid false labels text 49489 ConLecheX86.Text.Version9.fn.ib_rec_k_expected 49585 :=
  .of_fast binary_wf (by decide +kernel)

theorem code154 : Laid false labels text 49585 ConLecheX86.Text.Version9.fn.ib_rec_target 49678 :=
  .of_fast binary_wf (by decide +kernel)

theorem code155 : Laid false labels text 49678 ConLecheX86.Text.Version9.fn.ib_rec_ty_check 49976 :=
  .of_fast binary_wf (by decide +kernel)

theorem code156 : Laid false labels text 49976 ConLecheX86.Text.Version9.fn.ib_reduce_members 50330 :=
  .of_fast binary_wf (by decide +kernel)

theorem code157 : Laid false labels text 50330 ConLecheX86.Text.Version9.fn.ib_replace_apps 50900 :=
  .of_fast binary_wf (by decide +kernel)

theorem code158 : Laid false labels text 50900 ConLecheX86.Text.Version9.fn.ib_replace_fvars.seg0 51645 :=
  .of_fast binary_wf (by decide +kernel)

theorem code159 : Laid false labels text 51645 ConLecheX86.Text.Version9.fn.ib_replace_fvars.seg1 51684 :=
  .of_fast binary_wf (by decide +kernel)

theorem code160 : Laid false labels text 51684 ConLecheX86.Text.Version9.fn.ib_rule_binds 51711 :=
  .of_fast binary_wf (by decide +kernel)

theorem code161 : Laid false labels text 51711 ConLecheX86.Text.Version9.fn.ib_rule_out_all 51896 :=
  .of_fast binary_wf (by decide +kernel)

theorem code162 : Laid false labels text 51896 ConLecheX86.Text.Version9.fn.ib_rule_reads 52091 :=
  .of_fast binary_wf (by decide +kernel)

theorem code163 : Laid false labels text 52091 ConLecheX86.Text.Version9.fn.ib_stream_closed 52168 :=
  .of_fast binary_wf (by decide +kernel)

theorem code164 : Laid false labels text 52168 ConLecheX86.Text.Version9.fn.ib_stream_k_check 52297 :=
  .of_fast binary_wf (by decide +kernel)

theorem code165 : Laid false labels text 52297 ConLecheX86.Text.Version9.fn.ib_stream_nested_ok 52713 :=
  .of_fast binary_wf (by decide +kernel)

theorem code166 : Laid false labels text 52713 ConLecheX86.Text.Version9.fn.ib_stream_recs_check 52867 :=
  .of_fast binary_wf (by decide +kernel)

theorem code167 : Laid false labels text 52867 ConLecheX86.Text.Version9.fn.ib_stream_rules_check 53093 :=
  .of_fast binary_wf (by decide +kernel)

theorem code168 : Laid false labels text 53093 ConLecheX86.Text.Version9.fn.ib_stream_rules_shape 53156 :=
  .of_fast binary_wf (by decide +kernel)

theorem code169 : Laid false labels text 53156 ConLecheX86.Text.Version9.fn.ib_strip_pis 53316 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
