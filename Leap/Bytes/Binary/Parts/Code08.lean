module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code08

The parts from 129 on, before 142, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code129 : Laid false labels text 41574 ConLecheX86.Text.Version14.fn.ib_mentions_any 41950 :=
  .of_fast binary_wf (by decide +kernel)

theorem code130 : Laid false labels text 41950 ConLecheX86.Text.Version14.fn.ib_minors_from 42104 :=
  .of_fast binary_wf (by decide +kernel)

theorem code131 : Laid false labels text 42104 ConLecheX86.Text.Version14.fn.ib_name_nodup 42167 :=
  .of_fast binary_wf (by decide +kernel)

theorem code132 : Laid false labels text 42167 ConLecheX86.Text.Version14.fn.ib_nest_container 42467 :=
  .of_fast binary_wf (by decide +kernel)

theorem code133 : Laid false labels text 42467 ConLecheX86.Text.Version14.fn.ib_nest_crest 42663 :=
  .of_fast binary_wf (by decide +kernel)

theorem code134 : Laid false labels text 42663 ConLecheX86.Text.Version14.fn.ib_nest_frame_sorts 42792 :=
  .of_fast binary_wf (by decide +kernel)

theorem code135 : Laid false labels text 42792 ConLecheX86.Text.Version14.fn.ib_nest_group 43351 :=
  .of_fast binary_wf (by decide +kernel)

theorem code136 : Laid false labels text 43351 ConLecheX86.Text.Version14.fn.ib_nest_holes 43463 :=
  .of_fast binary_wf (by decide +kernel)

theorem code137 : Laid false labels text 43463 ConLecheX86.Text.Version14.fn.ib_nest_inst_type 43783 :=
  .of_fast binary_wf (by decide +kernel)

theorem code138 : Laid false labels text 43783 ConLecheX86.Text.Version14.fn.ib_nest_occ 44127 :=
  .of_fast binary_wf (by decide +kernel)

theorem code139 : Laid false labels text 44127 ConLecheX86.Text.Version14.fn.ib_nest_pos.seg0 44987 :=
  .of_fast binary_wf (by decide +kernel)

theorem code140 : Laid false labels text 44987 ConLecheX86.Text.Version14.fn.ib_nest_pos.seg1 45819 :=
  .of_fast binary_wf (by decide +kernel)

theorem code141 : Laid false labels text 45819 ConLecheX86.Text.Version14.fn.ib_nest_pos.seg2 46751 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
