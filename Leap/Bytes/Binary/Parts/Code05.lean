module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code05

The parts from 83 on, before 96, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section `text`.
Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code83 : Laid false labels text 27041 ConLecheX86.Text.Version14.fn.ib_class_fields_of 27349 :=
  .of_fast binary_wf (by decide +kernel)

theorem code84 : Laid false labels text 27349 ConLecheX86.Text.Version14.fn.ib_class_former_ty 27482 :=
  .of_fast binary_wf (by decide +kernel)

theorem code85 : Laid false labels text 27482 ConLecheX86.Text.Version14.fn.ib_class_gen_pieces.seg0 28229 :=
  .of_fast binary_wf (by decide +kernel)

theorem code86 : Laid false labels text 28229 ConLecheX86.Text.Version14.fn.ib_class_gen_pieces.seg1 28248 :=
  .of_fast binary_wf (by decide +kernel)

theorem code87 : Laid false labels text 28248 ConLecheX86.Text.Version14.fn.ib_class_gen_rec_ty 28515 :=
  .of_fast binary_wf (by decide +kernel)

theorem code88 : Laid false labels text 28515 ConLecheX86.Text.Version14.fn.ib_class_gen_rule.seg0 29385 :=
  .of_fast binary_wf (by decide +kernel)

theorem code89 : Laid false labels text 29385 ConLecheX86.Text.Version14.fn.ib_class_gen_rule.seg1 29464 :=
  .of_fast binary_wf (by decide +kernel)

theorem code90 : Laid false labels text 29464 ConLecheX86.Text.Version14.fn.ib_class_majors 29721 :=
  .of_fast binary_wf (by decide +kernel)

theorem code91 : Laid false labels text 29721 ConLecheX86.Text.Version14.fn.ib_class_minor_slot 29799 :=
  .of_fast binary_wf (by decide +kernel)

theorem code92 : Laid false labels text 29799 ConLecheX86.Text.Version14.fn.ib_class_minor_ty 30477 :=
  .of_fast binary_wf (by decide +kernel)

theorem code93 : Laid false labels text 30477 ConLecheX86.Text.Version14.fn.ib_class_prefix_binders 30721 :=
  .of_fast binary_wf (by decide +kernel)

theorem code94 : Laid false labels text 30721 ConLecheX86.Text.Version14.fn.ib_class_read 31051 :=
  .of_fast binary_wf (by decide +kernel)

theorem code95 : Laid false labels text 31051 ConLecheX86.Text.Version14.fn.ib_class_read_minor 31568 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
