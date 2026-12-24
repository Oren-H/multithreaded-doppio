module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version26

/-!
# A text over the bytes of its section: Code28

The parts from 494 on, before 507, of the 537 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code494 : Laid false labels text 191589 ConLecheX86.Text.Version26.fn.sg_env 191847 :=
  .of_fast binary_wf (by decide +kernel)

theorem code495 : Laid false labels text 191847 ConLecheX86.Text.Version26.fn.sg_gates.seg0 192767 :=
  .of_fast binary_wf (by decide +kernel)

theorem code496 : Laid false labels text 192767 ConLecheX86.Text.Version26.fn.sg_gates.seg1 192840 :=
  .of_fast binary_wf (by decide +kernel)

theorem code497 : Laid false labels text 192840 ConLecheX86.Text.Version26.fn.decl_gate 193086 :=
  .of_fast binary_wf (by decide +kernel)

theorem code498 : Laid false labels text 193086 ConLecheX86.Text.Version26.fn.pn_data 193086 :=
  .of_fast binary_wf (by decide +kernel)

theorem code499 : Laid false labels text 193086 ConLecheX86.Text.Version26.fn.lpu 193891 :=
  .of_fast binary_wf (by decide +kernel)

theorem code500 : Laid false labels text 193891 ConLecheX86.Text.Version26.fn.dom_match 194480 :=
  .of_fast binary_wf (by decide +kernel)

theorem code501 : Laid false labels text 194480 ConLecheX86.Text.Version26.fn.dom_match_lv 194983 :=
  .of_fast binary_wf (by decide +kernel)

theorem code502 : Laid false labels text 194983 ConLecheX86.Text.Version26.fn.st_gen_var_ls 195208 :=
  .of_fast binary_wf (by decide +kernel)

theorem code503 : Laid false labels text 195208 ConLecheX86.Text.Version26.fn.inst_lparams_x.seg0 196124 :=
  .of_fast binary_wf (by decide +kernel)

theorem code504 : Laid false labels text 196124 ConLecheX86.Text.Version26.fn.inst_lparams_x.seg1 196873 :=
  .of_fast binary_wf (by decide +kernel)

theorem code505 : Laid false labels text 196873 ConLecheX86.Text.Version26.fn.dom_match_go0 197031 :=
  .of_fast binary_wf (by decide +kernel)

theorem code506 : Laid false labels text 197031 ConLecheX86.Text.Version26.fn.lpu2 197777 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
