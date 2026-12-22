module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code09

The parts from 128 on, before 140, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code128 : Laid false labels text 40944 ConLecheX86.Text.Version9.fn.ib_mentions_any 41320 :=
  .of_fast binary_wf (by decide +kernel)

theorem code129 : Laid false labels text 41320 ConLecheX86.Text.Version9.fn.ib_minors_from 41474 :=
  .of_fast binary_wf (by decide +kernel)

theorem code130 : Laid false labels text 41474 ConLecheX86.Text.Version9.fn.ib_name_nodup 41537 :=
  .of_fast binary_wf (by decide +kernel)

theorem code131 : Laid false labels text 41537 ConLecheX86.Text.Version9.fn.ib_nest_container 41837 :=
  .of_fast binary_wf (by decide +kernel)

theorem code132 : Laid false labels text 41837 ConLecheX86.Text.Version9.fn.ib_nest_crest 42033 :=
  .of_fast binary_wf (by decide +kernel)

theorem code133 : Laid false labels text 42033 ConLecheX86.Text.Version9.fn.ib_nest_frame_sorts 42162 :=
  .of_fast binary_wf (by decide +kernel)

theorem code134 : Laid false labels text 42162 ConLecheX86.Text.Version9.fn.ib_nest_group 42721 :=
  .of_fast binary_wf (by decide +kernel)

theorem code135 : Laid false labels text 42721 ConLecheX86.Text.Version9.fn.ib_nest_holes 42833 :=
  .of_fast binary_wf (by decide +kernel)

theorem code136 : Laid false labels text 42833 ConLecheX86.Text.Version9.fn.ib_nest_inst_type 43153 :=
  .of_fast binary_wf (by decide +kernel)

theorem code137 : Laid false labels text 43153 ConLecheX86.Text.Version9.fn.ib_nest_occ 43497 :=
  .of_fast binary_wf (by decide +kernel)

theorem code138 : Laid false labels text 43497 ConLecheX86.Text.Version9.fn.ib_nest_pos.seg0 44357 :=
  .of_fast binary_wf (by decide +kernel)

theorem code139 : Laid false labels text 44357 ConLecheX86.Text.Version9.fn.ib_nest_pos.seg1 45189 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
