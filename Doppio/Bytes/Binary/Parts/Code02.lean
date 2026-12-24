module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version37

/-!
# A text over the bytes of its section: Code02

The parts from 34 on, before 59, of the 580 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code34 : Laid false labels text 14920 ConLecheX86.Text.Version37.fn.former_never_zero 15092 :=
  .of_fast binary_wf (by decide +kernel)

theorem code35 : Laid false labels text 15092 ConLecheX86.Text.Version37.fn.ensure_sort 15124 :=
  .of_fast binary_wf (by decide +kernel)

theorem code36 : Laid false labels text 15124 ConLecheX86.Text.Version37.fn.entry_layout.seg0 16355 :=
  .of_fast binary_wf (by decide +kernel)

theorem code37 : Laid false labels text 16355 ConLecheX86.Text.Version37.fn.entry_layout.seg1 17893 :=
  .of_fast binary_wf (by decide +kernel)

theorem code38 : Laid false labels text 17893 ConLecheX86.Text.Version37.fn.entry_layout.seg2 19094 :=
  .of_fast binary_wf (by decide +kernel)

theorem code39 : Laid false labels text 19094 ConLecheX86.Text.Version37.fn.entry_layout.seg3 20499 :=
  .of_fast binary_wf (by decide +kernel)

theorem code40 : Laid false labels text 20499 ConLecheX86.Text.Version37.fn.entry_layout.seg4 20774 :=
  .of_fast binary_wf (by decide +kernel)

theorem code41 : Laid false labels text 20774 ConLecheX86.Text.Version37.fn.env_facts_ok 21016 :=
  .of_fast binary_wf (by decide +kernel)

theorem code42 : Laid false labels text 21016 ConLecheX86.Text.Version37.fn.env_find 21118 :=
  .of_fast binary_wf (by decide +kernel)

theorem code43 : Laid false labels text 21118 ConLecheX86.Text.Version37.fn.env_find_proj 21171 :=
  .of_fast binary_wf (by decide +kernel)

theorem code44 : Laid false labels text 21171 ConLecheX86.Text.Version37.fn.env_find_table 21215 :=
  .of_fast binary_wf (by decide +kernel)

theorem code45 : Laid false labels text 21215 ConLecheX86.Text.Version37.fn.env_install_axiom 21248 :=
  .of_fast binary_wf (by decide +kernel)

theorem code46 : Laid false labels text 21248 ConLecheX86.Text.Version37.fn.env_install_block 21306 :=
  .of_fast binary_wf (by decide +kernel)

theorem code47 : Laid false labels text 21306 ConLecheX86.Text.Version37.fn.env_install_cv 21488 :=
  .of_fast binary_wf (by decide +kernel)

theorem code48 : Laid false labels text 21488 ConLecheX86.Text.Version37.fn.env_install_defn 21540 :=
  .of_fast binary_wf (by decide +kernel)

theorem code49 : Laid false labels text 21540 ConLecheX86.Text.Version37.fn.env_install_opaque 21576 :=
  .of_fast binary_wf (by decide +kernel)

theorem code50 : Laid false labels text 21576 ConLecheX86.Text.Version37.fn.env_install_quot 22528 :=
  .of_fast binary_wf (by decide +kernel)

theorem code51 : Laid false labels text 22528 ConLecheX86.Text.Version37.fn.env_install_thm 22564 :=
  .of_fast binary_wf (by decide +kernel)

theorem code52 : Laid false labels text 22564 ConLecheX86.Text.Version37.fn.env_lit_res 22970 :=
  .of_fast binary_wf (by decide +kernel)

theorem code53 : Laid false labels text 22970 ConLecheX86.Text.Version37.fn.eta_cert 23234 :=
  .of_fast binary_wf (by decide +kernel)

theorem code54 : Laid false labels text 23234 ConLecheX86.Text.Version37.fn.former_sort_loop 23343 :=
  .of_fast binary_wf (by decide +kernel)

theorem code55 : Laid false labels text 23343 ConLecheX86.Text.Version37.fn.fr_main 23516 :=
  .of_fast binary_wf (by decide +kernel)

theorem code56 : Laid false labels text 23516 ConLecheX86.Text.Version37.fn.fr_parse 23871 :=
  .of_fast binary_wf (by decide +kernel)

theorem code57 : Laid false labels text 23871 ConLecheX86.Text.Version37.fn.fr_reset_ids 24062 :=
  .of_fast binary_wf (by decide +kernel)

theorem code58 : Laid false labels text 24062 ConLecheX86.Text.Version37.fn.has_loose_bvar 24722 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
