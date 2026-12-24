module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version30

/-!
# A text over the bytes of its section: Code08

The parts from 158 on, before 182, of the 545 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code158 : Laid false labels text 53230 ConLecheX86.Text.Version30.fn.ib_rec_target 53323 :=
  .of_fast binary_wf (by decide +kernel)

theorem code159 : Laid false labels text 53323 ConLecheX86.Text.Version30.fn.ib_rec_ty_check 53621 :=
  .of_fast binary_wf (by decide +kernel)

theorem code160 : Laid false labels text 53621 ConLecheX86.Text.Version30.fn.ib_reduce_members 53975 :=
  .of_fast binary_wf (by decide +kernel)

theorem code161 : Laid false labels text 53975 ConLecheX86.Text.Version30.fn.ib_replace_apps 54545 :=
  .of_fast binary_wf (by decide +kernel)

theorem code162 : Laid false labels text 54545 ConLecheX86.Text.Version30.fn.ib_replace_fvars.seg0 55295 :=
  .of_fast binary_wf (by decide +kernel)

theorem code163 : Laid false labels text 55295 ConLecheX86.Text.Version30.fn.ib_replace_fvars.seg1 55341 :=
  .of_fast binary_wf (by decide +kernel)

theorem code164 : Laid false labels text 55341 ConLecheX86.Text.Version30.fn.ib_rule_binds 55368 :=
  .of_fast binary_wf (by decide +kernel)

theorem code165 : Laid false labels text 55368 ConLecheX86.Text.Version30.fn.ib_rule_out_all 55553 :=
  .of_fast binary_wf (by decide +kernel)

theorem code166 : Laid false labels text 55553 ConLecheX86.Text.Version30.fn.ib_rule_reads 55748 :=
  .of_fast binary_wf (by decide +kernel)

theorem code167 : Laid false labels text 55748 ConLecheX86.Text.Version30.fn.ib_stream_closed 55825 :=
  .of_fast binary_wf (by decide +kernel)

theorem code168 : Laid false labels text 55825 ConLecheX86.Text.Version30.fn.ib_stream_k_check 55954 :=
  .of_fast binary_wf (by decide +kernel)

theorem code169 : Laid false labels text 55954 ConLecheX86.Text.Version30.fn.ib_stream_nested_ok 56370 :=
  .of_fast binary_wf (by decide +kernel)

theorem code170 : Laid false labels text 56370 ConLecheX86.Text.Version30.fn.ib_stream_recs_check 56524 :=
  .of_fast binary_wf (by decide +kernel)

theorem code171 : Laid false labels text 56524 ConLecheX86.Text.Version30.fn.ib_stream_rules_check 56750 :=
  .of_fast binary_wf (by decide +kernel)

theorem code172 : Laid false labels text 56750 ConLecheX86.Text.Version30.fn.ib_stream_rules_shape 56813 :=
  .of_fast binary_wf (by decide +kernel)

theorem code173 : Laid false labels text 56813 ConLecheX86.Text.Version30.fn.ib_strip_pis 56973 :=
  .of_fast binary_wf (by decide +kernel)

theorem code174 : Laid false labels text 56973 ConLecheX86.Text.Version30.fn.ib_struct_ctor_resid 57155 :=
  .of_fast binary_wf (by decide +kernel)

theorem code175 : Laid false labels text 57155 ConLecheX86.Text.Version30.fn.ib_struct_proj_bodies 57406 :=
  .of_fast binary_wf (by decide +kernel)

theorem code176 : Laid false labels text 57406 ConLecheX86.Text.Version30.fn.ib_struct_used_later 57449 :=
  .of_fast binary_wf (by decide +kernel)

theorem code177 : Laid false labels text 57449 ConLecheX86.Text.Version30.fn.ib_target_abs 57943 :=
  .of_fast binary_wf (by decide +kernel)

theorem code178 : Laid false labels text 57943 ConLecheX86.Text.Version30.fn.ib_target_class_match 58113 :=
  .of_fast binary_wf (by decide +kernel)

theorem code179 : Laid false labels text 58113 ConLecheX86.Text.Version30.fn.ib_target_k53 58887 :=
  .of_fast binary_wf (by decide +kernel)

theorem code180 : Laid false labels text 58887 ConLecheX86.Text.Version30.fn.ib_target_major_nfs 59059 :=
  .of_fast binary_wf (by decide +kernel)

theorem code181 : Laid false labels text 59059 ConLecheX86.Text.Version30.fn.ib_target_major_of 59710 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
