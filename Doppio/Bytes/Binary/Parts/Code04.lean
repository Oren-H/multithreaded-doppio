module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version26

/-!
# A text over the bytes of its section: Code04

The parts from 77 on, before 98, of the 537 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code77 : Laid false labels text 27918 ConLecheX86.Text.Version26.fn.ib_check_ind_decl 28077 :=
  .of_fast binary_wf (by decide +kernel)

theorem code78 : Laid false labels text 28077 ConLecheX86.Text.Version26.fn.ib_check_inds 28314 :=
  .of_fast binary_wf (by decide +kernel)

theorem code79 : Laid false labels text 28314 ConLecheX86.Text.Version26.fn.ib_check_positivity 28514 :=
  .of_fast binary_wf (by decide +kernel)

theorem code80 : Laid false labels text 28514 ConLecheX86.Text.Version26.fn.ib_check_struct_doms 28611 :=
  .of_fast binary_wf (by decide +kernel)

theorem code81 : Laid false labels text 28611 ConLecheX86.Text.Version26.fn.ib_check_sum_ctor 29114 :=
  .of_fast binary_wf (by decide +kernel)

theorem code82 : Laid false labels text 29114 ConLecheX86.Text.Version26.fn.ib_check_tables 29400 :=
  .of_fast binary_wf (by decide +kernel)

theorem code83 : Laid false labels text 29400 ConLecheX86.Text.Version26.fn.ib_check_tele 29477 :=
  .of_fast binary_wf (by decide +kernel)

theorem code84 : Laid false labels text 29477 ConLecheX86.Text.Version26.fn.ib_class_fe_r 29675 :=
  .of_fast binary_wf (by decide +kernel)

theorem code85 : Laid false labels text 29675 ConLecheX86.Text.Version26.fn.ib_class_fields_agree 30044 :=
  .of_fast binary_wf (by decide +kernel)

theorem code86 : Laid false labels text 30044 ConLecheX86.Text.Version26.fn.ib_class_fields_of 30352 :=
  .of_fast binary_wf (by decide +kernel)

theorem code87 : Laid false labels text 30352 ConLecheX86.Text.Version26.fn.ib_class_former_ty 30485 :=
  .of_fast binary_wf (by decide +kernel)

theorem code88 : Laid false labels text 30485 ConLecheX86.Text.Version26.fn.ib_class_gen_pieces.seg0 31232 :=
  .of_fast binary_wf (by decide +kernel)

theorem code89 : Laid false labels text 31232 ConLecheX86.Text.Version26.fn.ib_class_gen_pieces.seg1 31251 :=
  .of_fast binary_wf (by decide +kernel)

theorem code90 : Laid false labels text 31251 ConLecheX86.Text.Version26.fn.ib_class_gen_rec_ty 31518 :=
  .of_fast binary_wf (by decide +kernel)

theorem code91 : Laid false labels text 31518 ConLecheX86.Text.Version26.fn.ib_class_gen_rule.seg0 32388 :=
  .of_fast binary_wf (by decide +kernel)

theorem code92 : Laid false labels text 32388 ConLecheX86.Text.Version26.fn.ib_class_gen_rule.seg1 32467 :=
  .of_fast binary_wf (by decide +kernel)

theorem code93 : Laid false labels text 32467 ConLecheX86.Text.Version26.fn.ib_class_majors 32724 :=
  .of_fast binary_wf (by decide +kernel)

theorem code94 : Laid false labels text 32724 ConLecheX86.Text.Version26.fn.ib_class_minor_slot 32802 :=
  .of_fast binary_wf (by decide +kernel)

theorem code95 : Laid false labels text 32802 ConLecheX86.Text.Version26.fn.ib_class_minor_ty 33480 :=
  .of_fast binary_wf (by decide +kernel)

theorem code96 : Laid false labels text 33480 ConLecheX86.Text.Version26.fn.ib_class_prefix_binders 33724 :=
  .of_fast binary_wf (by decide +kernel)

theorem code97 : Laid false labels text 33724 ConLecheX86.Text.Version26.fn.ib_class_read 34054 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
