module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code08

The parts from 115 on, before 128, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code115 : Laid false labels text 36710 ConLecheX86.Text.Version9.fn.ib_gen_rec_check 37435 :=
  .of_fast binary_wf (by decide +kernel)

theorem code116 : Laid false labels text 37435 ConLecheX86.Text.Version9.fn.ib_inst_pis_with 37511 :=
  .of_fast binary_wf (by decide +kernel)

theorem code117 : Laid false labels text 37511 ConLecheX86.Text.Version9.fn.ib_install 38060 :=
  .of_fast binary_wf (by decide +kernel)

theorem code118 : Laid false labels text 38060 ConLecheX86.Text.Version9.fn.ib_install_prefix 38154 :=
  .of_fast binary_wf (by decide +kernel)

theorem code119 : Laid false labels text 38154 ConLecheX86.Text.Version9.fn.ib_iota_parts_at 38828 :=
  .of_fast binary_wf (by decide +kernel)

theorem code120 : Laid false labels text 38828 ConLecheX86.Text.Version9.fn.ib_iota_parts_of 39212 :=
  .of_fast binary_wf (by decide +kernel)

theorem code121 : Laid false labels text 39212 ConLecheX86.Text.Version9.fn.ib_iota_parts_rel 39610 :=
  .of_fast binary_wf (by decide +kernel)

theorem code122 : Laid false labels text 39610 ConLecheX86.Text.Version9.fn.ib_iota_rec_of 39948 :=
  .of_fast binary_wf (by decide +kernel)

theorem code123 : Laid false labels text 39948 ConLecheX86.Text.Version9.fn.ib_is_rec 40198 :=
  .of_fast binary_wf (by decide +kernel)

theorem code124 : Laid false labels text 40198 ConLecheX86.Text.Version9.fn.ib_large_elim_allowed 40262 :=
  .of_fast binary_wf (by decide +kernel)

theorem code125 : Laid false labels text 40262 ConLecheX86.Text.Version9.fn.ib_lvl_eq 40556 :=
  .of_fast binary_wf (by decide +kernel)

theorem code126 : Laid false labels text 40556 ConLecheX86.Text.Version9.fn.ib_member_counts 40763 :=
  .of_fast binary_wf (by decide +kernel)

theorem code127 : Laid false labels text 40763 ConLecheX86.Text.Version9.fn.ib_member_flags_check 40944 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
