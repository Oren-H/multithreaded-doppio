module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version37

/-!
# A text over the bytes of its section: Code07

The parts from 149 on, before 176, of the 580 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code149 : Laid false labels text 52541 ConLecheX86.Text.Version37.fn.ib_nest_uniform 52845 :=
  .of_fast binary_wf (by decide +kernel)

theorem code150 : Laid false labels text 52845 ConLecheX86.Text.Version37.fn.ib_open_pis 53005 :=
  .of_fast binary_wf (by decide +kernel)

theorem code151 : Laid false labels text 53005 ConLecheX86.Text.Version37.fn.ib_param_levels 53113 :=
  .of_fast binary_wf (by decide +kernel)

theorem code152 : Laid false labels text 53113 ConLecheX86.Text.Version37.fn.ib_params_ok 53227 :=
  .of_fast binary_wf (by decide +kernel)

theorem code153 : Laid false labels text 53227 ConLecheX86.Text.Version37.fn.ib_pi_binders 53316 :=
  .of_fast binary_wf (by decide +kernel)

theorem code154 : Laid false labels text 53316 ConLecheX86.Text.Version37.fn.ib_read_block.seg0 54225 :=
  .of_fast binary_wf (by decide +kernel)

theorem code155 : Laid false labels text 54225 ConLecheX86.Text.Version37.fn.ib_read_block.seg1 54232 :=
  .of_fast binary_wf (by decide +kernel)

theorem code156 : Laid false labels text 54232 ConLecheX86.Text.Version37.fn.ib_rec_fire 54634 :=
  .of_fast binary_wf (by decide +kernel)

theorem code157 : Laid false labels text 54634 ConLecheX86.Text.Version37.fn.ib_rec_k_expected 54730 :=
  .of_fast binary_wf (by decide +kernel)

theorem code158 : Laid false labels text 54730 ConLecheX86.Text.Version37.fn.ib_rec_target 54823 :=
  .of_fast binary_wf (by decide +kernel)

theorem code159 : Laid false labels text 54823 ConLecheX86.Text.Version37.fn.ib_rec_ty_check 55121 :=
  .of_fast binary_wf (by decide +kernel)

theorem code160 : Laid false labels text 55121 ConLecheX86.Text.Version37.fn.ib_reduce_members 55475 :=
  .of_fast binary_wf (by decide +kernel)

theorem code161 : Laid false labels text 55475 ConLecheX86.Text.Version37.fn.ib_replace_apps 56232 :=
  .of_fast binary_wf (by decide +kernel)

theorem code162 : Laid false labels text 56232 ConLecheX86.Text.Version37.fn.ib_replace_fvars.seg0 57043 :=
  .of_fast binary_wf (by decide +kernel)

theorem code163 : Laid false labels text 57043 ConLecheX86.Text.Version37.fn.ib_replace_fvars.seg1 57219 :=
  .of_fast binary_wf (by decide +kernel)

theorem code164 : Laid false labels text 57219 ConLecheX86.Text.Version37.fn.ib_rule_binds 57246 :=
  .of_fast binary_wf (by decide +kernel)

theorem code165 : Laid false labels text 57246 ConLecheX86.Text.Version37.fn.ib_rule_out_all 57431 :=
  .of_fast binary_wf (by decide +kernel)

theorem code166 : Laid false labels text 57431 ConLecheX86.Text.Version37.fn.ib_rule_reads 57626 :=
  .of_fast binary_wf (by decide +kernel)

theorem code167 : Laid false labels text 57626 ConLecheX86.Text.Version37.fn.ib_stream_closed 57703 :=
  .of_fast binary_wf (by decide +kernel)

theorem code168 : Laid false labels text 57703 ConLecheX86.Text.Version37.fn.ib_stream_k_check 57832 :=
  .of_fast binary_wf (by decide +kernel)

theorem code169 : Laid false labels text 57832 ConLecheX86.Text.Version37.fn.ib_stream_nested_ok 58248 :=
  .of_fast binary_wf (by decide +kernel)

theorem code170 : Laid false labels text 58248 ConLecheX86.Text.Version37.fn.ib_stream_recs_check 58402 :=
  .of_fast binary_wf (by decide +kernel)

theorem code171 : Laid false labels text 58402 ConLecheX86.Text.Version37.fn.ib_stream_rules_check 58628 :=
  .of_fast binary_wf (by decide +kernel)

theorem code172 : Laid false labels text 58628 ConLecheX86.Text.Version37.fn.ib_stream_rules_shape 58691 :=
  .of_fast binary_wf (by decide +kernel)

theorem code173 : Laid false labels text 58691 ConLecheX86.Text.Version37.fn.ib_strip_pis 58851 :=
  .of_fast binary_wf (by decide +kernel)

theorem code174 : Laid false labels text 58851 ConLecheX86.Text.Version37.fn.ib_struct_ctor_resid 59033 :=
  .of_fast binary_wf (by decide +kernel)

theorem code175 : Laid false labels text 59033 ConLecheX86.Text.Version37.fn.ib_struct_proj_bodies 59284 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
