module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version37

/-!
# A text over the bytes of its section: Code25

The parts from 487 on, before 509, of the 580 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code487 : Laid false labels text 193493 ConLecheX86.Text.Version37.fn.cap_tiers 193629 :=
  .of_fast binary_wf (by decide +kernel)

theorem code488 : Laid false labels text 193629 ConLecheX86.Text.Version37.fn.lp_mark 193990 :=
  .of_fast binary_wf (by decide +kernel)

theorem code489 : Laid false labels text 193990 ConLecheX86.Text.Version37.fn.pa_let 194313 :=
  .of_fast binary_wf (by decide +kernel)

theorem code490 : Laid false labels text 194313 ConLecheX86.Text.Version37.fn.lm_get 194397 :=
  .of_fast binary_wf (by decide +kernel)

theorem code491 : Laid false labels text 194397 ConLecheX86.Text.Version37.fn.lm_put 194483 :=
  .of_fast binary_wf (by decide +kernel)

theorem code492 : Laid false labels text 194483 ConLecheX86.Text.Version37.fn.ps_pick 194509 :=
  .of_fast binary_wf (by decide +kernel)

theorem code493 : Laid false labels text 194509 ConLecheX86.Text.Version37.fn.ps_hex 194647 :=
  .of_fast binary_wf (by decide +kernel)

theorem code494 : Laid false labels text 194647 ConLecheX86.Text.Version37.fn.st_mk_bytelit 194697 :=
  .of_fast binary_wf (by decide +kernel)

theorem code495 : Laid false labels text 194697 ConLecheX86.Text.Version37.fn.sg_cert 194936 :=
  .of_fast binary_wf (by decide +kernel)

theorem code496 : Laid false labels text 194936 ConLecheX86.Text.Version37.fn.sg_env 195194 :=
  .of_fast binary_wf (by decide +kernel)

theorem code497 : Laid false labels text 195194 ConLecheX86.Text.Version37.fn.sg_gates.seg0 196114 :=
  .of_fast binary_wf (by decide +kernel)

theorem code498 : Laid false labels text 196114 ConLecheX86.Text.Version37.fn.sg_gates.seg1 196187 :=
  .of_fast binary_wf (by decide +kernel)

theorem code499 : Laid false labels text 196187 ConLecheX86.Text.Version37.fn.decl_gate 196433 :=
  .of_fast binary_wf (by decide +kernel)

theorem code500 : Laid false labels text 196433 ConLecheX86.Text.Version37.fn.pn_data 196433 :=
  .of_fast binary_wf (by decide +kernel)

theorem code501 : Laid false labels text 196433 ConLecheX86.Text.Version37.fn.lpu 197238 :=
  .of_fast binary_wf (by decide +kernel)

theorem code502 : Laid false labels text 197238 ConLecheX86.Text.Version37.fn.dom_match 197827 :=
  .of_fast binary_wf (by decide +kernel)

theorem code503 : Laid false labels text 197827 ConLecheX86.Text.Version37.fn.dom_match_lv 198330 :=
  .of_fast binary_wf (by decide +kernel)

theorem code504 : Laid false labels text 198330 ConLecheX86.Text.Version37.fn.st_gen_var_ls 198555 :=
  .of_fast binary_wf (by decide +kernel)

theorem code505 : Laid false labels text 198555 ConLecheX86.Text.Version37.fn.inst_lparams_x.seg0 199471 :=
  .of_fast binary_wf (by decide +kernel)

theorem code506 : Laid false labels text 199471 ConLecheX86.Text.Version37.fn.inst_lparams_x.seg1 200220 :=
  .of_fast binary_wf (by decide +kernel)

theorem code507 : Laid false labels text 200220 ConLecheX86.Text.Version37.fn.dom_match_go0 200378 :=
  .of_fast binary_wf (by decide +kernel)

theorem code508 : Laid false labels text 200378 ConLecheX86.Text.Version37.fn.lpu2 201124 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
