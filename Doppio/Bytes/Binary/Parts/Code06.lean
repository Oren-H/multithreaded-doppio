module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version26

/-!
# A text over the bytes of its section: Code06

The parts from 119 on, before 141, of the 537 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code119 : Laid false labels text 40355 ConLecheX86.Text.Version26.fn.ib_gen_rec_check 41080 :=
  .of_fast binary_wf (by decide +kernel)

theorem code120 : Laid false labels text 41080 ConLecheX86.Text.Version26.fn.ib_inst_pis_with 41156 :=
  .of_fast binary_wf (by decide +kernel)

theorem code121 : Laid false labels text 41156 ConLecheX86.Text.Version26.fn.ib_install 41705 :=
  .of_fast binary_wf (by decide +kernel)

theorem code122 : Laid false labels text 41705 ConLecheX86.Text.Version26.fn.ib_install_prefix 41799 :=
  .of_fast binary_wf (by decide +kernel)

theorem code123 : Laid false labels text 41799 ConLecheX86.Text.Version26.fn.ib_iota_parts_at 42473 :=
  .of_fast binary_wf (by decide +kernel)

theorem code124 : Laid false labels text 42473 ConLecheX86.Text.Version26.fn.ib_iota_parts_of 42857 :=
  .of_fast binary_wf (by decide +kernel)

theorem code125 : Laid false labels text 42857 ConLecheX86.Text.Version26.fn.ib_iota_parts_rel 43255 :=
  .of_fast binary_wf (by decide +kernel)

theorem code126 : Laid false labels text 43255 ConLecheX86.Text.Version26.fn.ib_iota_rec_of 43593 :=
  .of_fast binary_wf (by decide +kernel)

theorem code127 : Laid false labels text 43593 ConLecheX86.Text.Version26.fn.ib_is_rec 43843 :=
  .of_fast binary_wf (by decide +kernel)

theorem code128 : Laid false labels text 43843 ConLecheX86.Text.Version26.fn.ib_large_elim_allowed 43907 :=
  .of_fast binary_wf (by decide +kernel)

theorem code129 : Laid false labels text 43907 ConLecheX86.Text.Version26.fn.ib_lvl_eq 44201 :=
  .of_fast binary_wf (by decide +kernel)

theorem code130 : Laid false labels text 44201 ConLecheX86.Text.Version26.fn.ib_member_counts 44408 :=
  .of_fast binary_wf (by decide +kernel)

theorem code131 : Laid false labels text 44408 ConLecheX86.Text.Version26.fn.ib_member_flags_check 44589 :=
  .of_fast binary_wf (by decide +kernel)

theorem code132 : Laid false labels text 44589 ConLecheX86.Text.Version26.fn.ib_mentions_any 44965 :=
  .of_fast binary_wf (by decide +kernel)

theorem code133 : Laid false labels text 44965 ConLecheX86.Text.Version26.fn.ib_minors_from 45119 :=
  .of_fast binary_wf (by decide +kernel)

theorem code134 : Laid false labels text 45119 ConLecheX86.Text.Version26.fn.ib_name_nodup 45182 :=
  .of_fast binary_wf (by decide +kernel)

theorem code135 : Laid false labels text 45182 ConLecheX86.Text.Version26.fn.ib_nest_container 45482 :=
  .of_fast binary_wf (by decide +kernel)

theorem code136 : Laid false labels text 45482 ConLecheX86.Text.Version26.fn.ib_nest_crest 45678 :=
  .of_fast binary_wf (by decide +kernel)

theorem code137 : Laid false labels text 45678 ConLecheX86.Text.Version26.fn.ib_nest_frame_sorts 45807 :=
  .of_fast binary_wf (by decide +kernel)

theorem code138 : Laid false labels text 45807 ConLecheX86.Text.Version26.fn.ib_nest_group 46366 :=
  .of_fast binary_wf (by decide +kernel)

theorem code139 : Laid false labels text 46366 ConLecheX86.Text.Version26.fn.ib_nest_holes 46478 :=
  .of_fast binary_wf (by decide +kernel)

theorem code140 : Laid false labels text 46478 ConLecheX86.Text.Version26.fn.ib_nest_inst_type 46798 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
