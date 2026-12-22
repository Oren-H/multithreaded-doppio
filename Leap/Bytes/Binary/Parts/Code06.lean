module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code06

The parts from 88 on, before 98, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section `text`.
Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code88 : Laid false labels text 28755 ConLecheX86.Text.Version9.fn.ib_class_gen_rule.seg1 28834 :=
  .of_fast binary_wf (by decide +kernel)

theorem code89 : Laid false labels text 28834 ConLecheX86.Text.Version9.fn.ib_class_majors 29091 :=
  .of_fast binary_wf (by decide +kernel)

theorem code90 : Laid false labels text 29091 ConLecheX86.Text.Version9.fn.ib_class_minor_slot 29169 :=
  .of_fast binary_wf (by decide +kernel)

theorem code91 : Laid false labels text 29169 ConLecheX86.Text.Version9.fn.ib_class_minor_ty 29847 :=
  .of_fast binary_wf (by decide +kernel)

theorem code92 : Laid false labels text 29847 ConLecheX86.Text.Version9.fn.ib_class_prefix_binders 30091 :=
  .of_fast binary_wf (by decide +kernel)

theorem code93 : Laid false labels text 30091 ConLecheX86.Text.Version9.fn.ib_class_read 30421 :=
  .of_fast binary_wf (by decide +kernel)

theorem code94 : Laid false labels text 30421 ConLecheX86.Text.Version9.fn.ib_class_read_minor 30938 :=
  .of_fast binary_wf (by decide +kernel)

theorem code95 : Laid false labels text 30938 ConLecheX86.Text.Version9.fn.ib_class_read_slots 31485 :=
  .of_fast binary_wf (by decide +kernel)

theorem code96 : Laid false labels text 31485 ConLecheX86.Text.Version9.fn.ib_class_rec_tys_ok 31986 :=
  .of_fast binary_wf (by decide +kernel)

theorem code97 : Laid false labels text 31986 ConLecheX86.Text.Version9.fn.ib_class_rules_ok 32638 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
