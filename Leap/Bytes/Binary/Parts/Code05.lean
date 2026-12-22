module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code05

The parts from 70 on, before 88, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section `text`.
Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code70 : Laid false labels text 24029 ConLecheX86.Text.Version9.fn.ib_check_bound 24057 :=
  .of_fast binary_wf (by decide +kernel)

theorem code71 : Laid false labels text 24057 ConLecheX86.Text.Version9.fn.ib_check_ctors 24184 :=
  .of_fast binary_wf (by decide +kernel)

theorem code72 : Laid false labels text 24184 ConLecheX86.Text.Version9.fn.ib_check_idx_sorts 24285 :=
  .of_fast binary_wf (by decide +kernel)

theorem code73 : Laid false labels text 24285 ConLecheX86.Text.Version9.fn.ib_check_ind_decl 24444 :=
  .of_fast binary_wf (by decide +kernel)

theorem code74 : Laid false labels text 24444 ConLecheX86.Text.Version9.fn.ib_check_inds 24681 :=
  .of_fast binary_wf (by decide +kernel)

theorem code75 : Laid false labels text 24681 ConLecheX86.Text.Version9.fn.ib_check_positivity 24881 :=
  .of_fast binary_wf (by decide +kernel)

theorem code76 : Laid false labels text 24881 ConLecheX86.Text.Version9.fn.ib_check_struct_doms 24978 :=
  .of_fast binary_wf (by decide +kernel)

theorem code77 : Laid false labels text 24978 ConLecheX86.Text.Version9.fn.ib_check_sum_ctor 25481 :=
  .of_fast binary_wf (by decide +kernel)

theorem code78 : Laid false labels text 25481 ConLecheX86.Text.Version9.fn.ib_check_tables 25767 :=
  .of_fast binary_wf (by decide +kernel)

theorem code79 : Laid false labels text 25767 ConLecheX86.Text.Version9.fn.ib_check_tele 25844 :=
  .of_fast binary_wf (by decide +kernel)

theorem code80 : Laid false labels text 25844 ConLecheX86.Text.Version9.fn.ib_class_fe_r 26042 :=
  .of_fast binary_wf (by decide +kernel)

theorem code81 : Laid false labels text 26042 ConLecheX86.Text.Version9.fn.ib_class_fields_agree 26411 :=
  .of_fast binary_wf (by decide +kernel)

theorem code82 : Laid false labels text 26411 ConLecheX86.Text.Version9.fn.ib_class_fields_of 26719 :=
  .of_fast binary_wf (by decide +kernel)

theorem code83 : Laid false labels text 26719 ConLecheX86.Text.Version9.fn.ib_class_former_ty 26852 :=
  .of_fast binary_wf (by decide +kernel)

theorem code84 : Laid false labels text 26852 ConLecheX86.Text.Version9.fn.ib_class_gen_pieces.seg0 27599 :=
  .of_fast binary_wf (by decide +kernel)

theorem code85 : Laid false labels text 27599 ConLecheX86.Text.Version9.fn.ib_class_gen_pieces.seg1 27618 :=
  .of_fast binary_wf (by decide +kernel)

theorem code86 : Laid false labels text 27618 ConLecheX86.Text.Version9.fn.ib_class_gen_rec_ty 27885 :=
  .of_fast binary_wf (by decide +kernel)

theorem code87 : Laid false labels text 27885 ConLecheX86.Text.Version9.fn.ib_class_gen_rule.seg0 28755 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
