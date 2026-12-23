module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code07

The parts from 113 on, before 129, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code113 : Laid false labels text 36666 ConLecheX86.Text.Version14.fn.ib_flags_at 36881 :=
  .of_fast binary_wf (by decide +kernel)

theorem code114 : Laid false labels text 36881 ConLecheX86.Text.Version14.fn.ib_former_shape 36934 :=
  .of_fast binary_wf (by decide +kernel)

theorem code115 : Laid false labels text 36934 ConLecheX86.Text.Version14.fn.ib_fvar_range 37340 :=
  .of_fast binary_wf (by decide +kernel)

theorem code116 : Laid false labels text 37340 ConLecheX86.Text.Version14.fn.ib_gen_rec_check 38065 :=
  .of_fast binary_wf (by decide +kernel)

theorem code117 : Laid false labels text 38065 ConLecheX86.Text.Version14.fn.ib_inst_pis_with 38141 :=
  .of_fast binary_wf (by decide +kernel)

theorem code118 : Laid false labels text 38141 ConLecheX86.Text.Version14.fn.ib_install 38690 :=
  .of_fast binary_wf (by decide +kernel)

theorem code119 : Laid false labels text 38690 ConLecheX86.Text.Version14.fn.ib_install_prefix 38784 :=
  .of_fast binary_wf (by decide +kernel)

theorem code120 : Laid false labels text 38784 ConLecheX86.Text.Version14.fn.ib_iota_parts_at 39458 :=
  .of_fast binary_wf (by decide +kernel)

theorem code121 : Laid false labels text 39458 ConLecheX86.Text.Version14.fn.ib_iota_parts_of 39842 :=
  .of_fast binary_wf (by decide +kernel)

theorem code122 : Laid false labels text 39842 ConLecheX86.Text.Version14.fn.ib_iota_parts_rel 40240 :=
  .of_fast binary_wf (by decide +kernel)

theorem code123 : Laid false labels text 40240 ConLecheX86.Text.Version14.fn.ib_iota_rec_of 40578 :=
  .of_fast binary_wf (by decide +kernel)

theorem code124 : Laid false labels text 40578 ConLecheX86.Text.Version14.fn.ib_is_rec 40828 :=
  .of_fast binary_wf (by decide +kernel)

theorem code125 : Laid false labels text 40828 ConLecheX86.Text.Version14.fn.ib_large_elim_allowed 40892 :=
  .of_fast binary_wf (by decide +kernel)

theorem code126 : Laid false labels text 40892 ConLecheX86.Text.Version14.fn.ib_lvl_eq 41186 :=
  .of_fast binary_wf (by decide +kernel)

theorem code127 : Laid false labels text 41186 ConLecheX86.Text.Version14.fn.ib_member_counts 41393 :=
  .of_fast binary_wf (by decide +kernel)

theorem code128 : Laid false labels text 41393 ConLecheX86.Text.Version14.fn.ib_member_flags_check 41574 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
