module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version30

/-!
# A text over the bytes of its section: Code02

The parts from 29 on, before 53, of the 545 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code29 : Laid false labels text 13145 ConLecheX86.Text.Version30.fn.dm_cert_check 13372 :=
  .of_fast binary_wf (by decide +kernel)

theorem code30 : Laid false labels text 13372 ConLecheX86.Text.Version30.fn.dm_cert_guard 13435 :=
  .of_fast binary_wf (by decide +kernel)

theorem code31 : Laid false labels text 13435 ConLecheX86.Text.Version30.fn.dm_tp_check 13532 :=
  .of_fast binary_wf (by decide +kernel)

theorem code32 : Laid false labels text 13532 ConLecheX86.Text.Version30.fn.dm_tp_guard 13663 :=
  .of_fast binary_wf (by decide +kernel)

theorem code33 : Laid false labels text 13663 ConLecheX86.Text.Version30.fn.drv_fold 14038 :=
  .of_fast binary_wf (by decide +kernel)

theorem code34 : Laid false labels text 14038 ConLecheX86.Text.Version30.fn.former_never_zero 14210 :=
  .of_fast binary_wf (by decide +kernel)

theorem code35 : Laid false labels text 14210 ConLecheX86.Text.Version30.fn.ensure_sort 14242 :=
  .of_fast binary_wf (by decide +kernel)

theorem code36 : Laid false labels text 14242 ConLecheX86.Text.Version30.fn.entry_layout.seg0 15465 :=
  .of_fast binary_wf (by decide +kernel)

theorem code37 : Laid false labels text 15465 ConLecheX86.Text.Version30.fn.entry_layout.seg1 17010 :=
  .of_fast binary_wf (by decide +kernel)

theorem code38 : Laid false labels text 17010 ConLecheX86.Text.Version30.fn.entry_layout.seg2 18217 :=
  .of_fast binary_wf (by decide +kernel)

theorem code39 : Laid false labels text 18217 ConLecheX86.Text.Version30.fn.entry_layout.seg3 19630 :=
  .of_fast binary_wf (by decide +kernel)

theorem code40 : Laid false labels text 19630 ConLecheX86.Text.Version30.fn.entry_layout.seg4 19892 :=
  .of_fast binary_wf (by decide +kernel)

theorem code41 : Laid false labels text 19892 ConLecheX86.Text.Version30.fn.env_facts_ok 20134 :=
  .of_fast binary_wf (by decide +kernel)

theorem code42 : Laid false labels text 20134 ConLecheX86.Text.Version30.fn.env_find 20236 :=
  .of_fast binary_wf (by decide +kernel)

theorem code43 : Laid false labels text 20236 ConLecheX86.Text.Version30.fn.env_find_proj 20289 :=
  .of_fast binary_wf (by decide +kernel)

theorem code44 : Laid false labels text 20289 ConLecheX86.Text.Version30.fn.env_find_table 20333 :=
  .of_fast binary_wf (by decide +kernel)

theorem code45 : Laid false labels text 20333 ConLecheX86.Text.Version30.fn.env_install_axiom 20366 :=
  .of_fast binary_wf (by decide +kernel)

theorem code46 : Laid false labels text 20366 ConLecheX86.Text.Version30.fn.env_install_block 20424 :=
  .of_fast binary_wf (by decide +kernel)

theorem code47 : Laid false labels text 20424 ConLecheX86.Text.Version30.fn.env_install_cv 20606 :=
  .of_fast binary_wf (by decide +kernel)

theorem code48 : Laid false labels text 20606 ConLecheX86.Text.Version30.fn.env_install_defn 20658 :=
  .of_fast binary_wf (by decide +kernel)

theorem code49 : Laid false labels text 20658 ConLecheX86.Text.Version30.fn.env_install_opaque 20694 :=
  .of_fast binary_wf (by decide +kernel)

theorem code50 : Laid false labels text 20694 ConLecheX86.Text.Version30.fn.env_install_quot 21646 :=
  .of_fast binary_wf (by decide +kernel)

theorem code51 : Laid false labels text 21646 ConLecheX86.Text.Version30.fn.env_install_thm 21682 :=
  .of_fast binary_wf (by decide +kernel)

theorem code52 : Laid false labels text 21682 ConLecheX86.Text.Version30.fn.env_lit_res 22088 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
