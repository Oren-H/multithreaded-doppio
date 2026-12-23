module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code03

The parts from 38 on, before 62, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section `text`.
Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code38 : Laid false labels text 17136 ConLecheX86.Text.Version14.fn.env_facts_ok 17378 :=
  .of_fast binary_wf (by decide +kernel)

theorem code39 : Laid false labels text 17378 ConLecheX86.Text.Version14.fn.env_find 17480 :=
  .of_fast binary_wf (by decide +kernel)

theorem code40 : Laid false labels text 17480 ConLecheX86.Text.Version14.fn.env_find_proj 17533 :=
  .of_fast binary_wf (by decide +kernel)

theorem code41 : Laid false labels text 17533 ConLecheX86.Text.Version14.fn.env_find_table 17577 :=
  .of_fast binary_wf (by decide +kernel)

theorem code42 : Laid false labels text 17577 ConLecheX86.Text.Version14.fn.env_install_axiom 17610 :=
  .of_fast binary_wf (by decide +kernel)

theorem code43 : Laid false labels text 17610 ConLecheX86.Text.Version14.fn.env_install_block 17668 :=
  .of_fast binary_wf (by decide +kernel)

theorem code44 : Laid false labels text 17668 ConLecheX86.Text.Version14.fn.env_install_cv 17850 :=
  .of_fast binary_wf (by decide +kernel)

theorem code45 : Laid false labels text 17850 ConLecheX86.Text.Version14.fn.env_install_defn 17902 :=
  .of_fast binary_wf (by decide +kernel)

theorem code46 : Laid false labels text 17902 ConLecheX86.Text.Version14.fn.env_install_opaque 17938 :=
  .of_fast binary_wf (by decide +kernel)

theorem code47 : Laid false labels text 17938 ConLecheX86.Text.Version14.fn.env_install_quot 18890 :=
  .of_fast binary_wf (by decide +kernel)

theorem code48 : Laid false labels text 18890 ConLecheX86.Text.Version14.fn.env_install_thm 18926 :=
  .of_fast binary_wf (by decide +kernel)

theorem code49 : Laid false labels text 18926 ConLecheX86.Text.Version14.fn.env_lit_res 19332 :=
  .of_fast binary_wf (by decide +kernel)

theorem code50 : Laid false labels text 19332 ConLecheX86.Text.Version14.fn.eta_cert 19594 :=
  .of_fast binary_wf (by decide +kernel)

theorem code51 : Laid false labels text 19594 ConLecheX86.Text.Version14.fn.former_sort_loop 19701 :=
  .of_fast binary_wf (by decide +kernel)

theorem code52 : Laid false labels text 19701 ConLecheX86.Text.Version14.fn.fr_main 19874 :=
  .of_fast binary_wf (by decide +kernel)

theorem code53 : Laid false labels text 19874 ConLecheX86.Text.Version14.fn.fr_parse 20107 :=
  .of_fast binary_wf (by decide +kernel)

theorem code54 : Laid false labels text 20107 ConLecheX86.Text.Version14.fn.fr_reset_ids 20177 :=
  .of_fast binary_wf (by decide +kernel)

theorem code55 : Laid false labels text 20177 ConLecheX86.Text.Version14.fn.has_loose_bvar 20837 :=
  .of_fast binary_wf (by decide +kernel)

theorem code56 : Laid false labels text 20837 ConLecheX86.Text.Version14.fn.ib_abs_ctor_sorts 20997 :=
  .of_fast binary_wf (by decide +kernel)

theorem code57 : Laid false labels text 20997 ConLecheX86.Text.Version14.fn.ib_alloc 21042 :=
  .of_fast binary_wf (by decide +kernel)

theorem code58 : Laid false labels text 21042 ConLecheX86.Text.Version14.fn.ib_ann_eq 21257 :=
  .of_fast binary_wf (by decide +kernel)

theorem code59 : Laid false labels text 21257 ConLecheX86.Text.Version14.fn.ib_ann_ident 21569 :=
  .of_fast binary_wf (by decide +kernel)

theorem code60 : Laid false labels text 21569 ConLecheX86.Text.Version14.fn.ib_aux_rule_fire 21794 :=
  .of_fast binary_wf (by decide +kernel)

theorem code61 : Laid false labels text 21794 ConLecheX86.Text.Version14.fn.ib_block_flags_check 22125 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
