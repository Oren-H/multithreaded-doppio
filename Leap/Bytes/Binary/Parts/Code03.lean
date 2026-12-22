module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code03

The parts from 36 on, before 54, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section `text`.
Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code36 : Laid false labels text 15221 ConLecheX86.Text.Version9.fn.entry_layout.seg3 16506 :=
  .of_fast binary_wf (by decide +kernel)

theorem code37 : Laid false labels text 16506 ConLecheX86.Text.Version9.fn.env_facts_ok 16748 :=
  .of_fast binary_wf (by decide +kernel)

theorem code38 : Laid false labels text 16748 ConLecheX86.Text.Version9.fn.env_find 16850 :=
  .of_fast binary_wf (by decide +kernel)

theorem code39 : Laid false labels text 16850 ConLecheX86.Text.Version9.fn.env_find_proj 16903 :=
  .of_fast binary_wf (by decide +kernel)

theorem code40 : Laid false labels text 16903 ConLecheX86.Text.Version9.fn.env_find_table 16947 :=
  .of_fast binary_wf (by decide +kernel)

theorem code41 : Laid false labels text 16947 ConLecheX86.Text.Version9.fn.env_install_axiom 16980 :=
  .of_fast binary_wf (by decide +kernel)

theorem code42 : Laid false labels text 16980 ConLecheX86.Text.Version9.fn.env_install_block 17038 :=
  .of_fast binary_wf (by decide +kernel)

theorem code43 : Laid false labels text 17038 ConLecheX86.Text.Version9.fn.env_install_cv 17220 :=
  .of_fast binary_wf (by decide +kernel)

theorem code44 : Laid false labels text 17220 ConLecheX86.Text.Version9.fn.env_install_defn 17272 :=
  .of_fast binary_wf (by decide +kernel)

theorem code45 : Laid false labels text 17272 ConLecheX86.Text.Version9.fn.env_install_opaque 17308 :=
  .of_fast binary_wf (by decide +kernel)

theorem code46 : Laid false labels text 17308 ConLecheX86.Text.Version9.fn.env_install_quot 18260 :=
  .of_fast binary_wf (by decide +kernel)

theorem code47 : Laid false labels text 18260 ConLecheX86.Text.Version9.fn.env_install_thm 18296 :=
  .of_fast binary_wf (by decide +kernel)

theorem code48 : Laid false labels text 18296 ConLecheX86.Text.Version9.fn.env_lit_res 18702 :=
  .of_fast binary_wf (by decide +kernel)

theorem code49 : Laid false labels text 18702 ConLecheX86.Text.Version9.fn.eta_cert 18964 :=
  .of_fast binary_wf (by decide +kernel)

theorem code50 : Laid false labels text 18964 ConLecheX86.Text.Version9.fn.former_sort_loop 19071 :=
  .of_fast binary_wf (by decide +kernel)

theorem code51 : Laid false labels text 19071 ConLecheX86.Text.Version9.fn.fr_main 19244 :=
  .of_fast binary_wf (by decide +kernel)

theorem code52 : Laid false labels text 19244 ConLecheX86.Text.Version9.fn.fr_parse 19477 :=
  .of_fast binary_wf (by decide +kernel)

theorem code53 : Laid false labels text 19477 ConLecheX86.Text.Version9.fn.fr_reset_ids 19547 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
