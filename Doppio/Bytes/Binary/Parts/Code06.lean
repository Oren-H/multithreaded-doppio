module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version37

/-!
# A text over the bytes of its section: Code06

The parts from 131 on, before 149, of the 580 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code131 : Laid false labels text 45511 ConLecheX86.Text.Version37.fn.ib_member_flags_check 45692 :=
  .of_fast binary_wf (by decide +kernel)

theorem code132 : Laid false labels text 45692 ConLecheX86.Text.Version37.fn.ib_mentions_any 46266 :=
  .of_fast binary_wf (by decide +kernel)

theorem code133 : Laid false labels text 46266 ConLecheX86.Text.Version37.fn.ib_minors_from 46420 :=
  .of_fast binary_wf (by decide +kernel)

theorem code134 : Laid false labels text 46420 ConLecheX86.Text.Version37.fn.ib_name_nodup 46483 :=
  .of_fast binary_wf (by decide +kernel)

theorem code135 : Laid false labels text 46483 ConLecheX86.Text.Version37.fn.ib_nest_container 46783 :=
  .of_fast binary_wf (by decide +kernel)

theorem code136 : Laid false labels text 46783 ConLecheX86.Text.Version37.fn.ib_nest_crest 46979 :=
  .of_fast binary_wf (by decide +kernel)

theorem code137 : Laid false labels text 46979 ConLecheX86.Text.Version37.fn.ib_nest_frame_sorts 47108 :=
  .of_fast binary_wf (by decide +kernel)

theorem code138 : Laid false labels text 47108 ConLecheX86.Text.Version37.fn.ib_nest_group 47667 :=
  .of_fast binary_wf (by decide +kernel)

theorem code139 : Laid false labels text 47667 ConLecheX86.Text.Version37.fn.ib_nest_holes 47779 :=
  .of_fast binary_wf (by decide +kernel)

theorem code140 : Laid false labels text 47779 ConLecheX86.Text.Version37.fn.ib_nest_inst_type 48099 :=
  .of_fast binary_wf (by decide +kernel)

theorem code141 : Laid false labels text 48099 ConLecheX86.Text.Version37.fn.ib_nest_occ 48642 :=
  .of_fast binary_wf (by decide +kernel)

theorem code142 : Laid false labels text 48642 ConLecheX86.Text.Version37.fn.ib_nest_pos.seg0 49502 :=
  .of_fast binary_wf (by decide +kernel)

theorem code143 : Laid false labels text 49502 ConLecheX86.Text.Version37.fn.ib_nest_pos.seg1 50334 :=
  .of_fast binary_wf (by decide +kernel)

theorem code144 : Laid false labels text 50334 ConLecheX86.Text.Version37.fn.ib_nest_pos.seg2 51266 :=
  .of_fast binary_wf (by decide +kernel)

theorem code145 : Laid false labels text 51266 ConLecheX86.Text.Version37.fn.ib_nest_pos.seg3 51597 :=
  .of_fast binary_wf (by decide +kernel)

theorem code146 : Laid false labels text 51597 ConLecheX86.Text.Version37.fn.ib_nest_root 51750 :=
  .of_fast binary_wf (by decide +kernel)

theorem code147 : Laid false labels text 51750 ConLecheX86.Text.Version37.fn.ib_nest_seeds 51901 :=
  .of_fast binary_wf (by decide +kernel)

theorem code148 : Laid false labels text 51901 ConLecheX86.Text.Version37.fn.ib_nest_state 52541 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
