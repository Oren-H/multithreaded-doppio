module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version37

/-!
# A text over the bytes of its section: Code04

The parts from 88 on, before 108, of the 580 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code88 : Laid false labels text 31367 ConLecheX86.Text.Version37.fn.ib_class_gen_pieces.seg0 32114 :=
  .of_fast binary_wf (by decide +kernel)

theorem code89 : Laid false labels text 32114 ConLecheX86.Text.Version37.fn.ib_class_gen_pieces.seg1 32133 :=
  .of_fast binary_wf (by decide +kernel)

theorem code90 : Laid false labels text 32133 ConLecheX86.Text.Version37.fn.ib_class_gen_rec_ty 32400 :=
  .of_fast binary_wf (by decide +kernel)

theorem code91 : Laid false labels text 32400 ConLecheX86.Text.Version37.fn.ib_class_gen_rule.seg0 33270 :=
  .of_fast binary_wf (by decide +kernel)

theorem code92 : Laid false labels text 33270 ConLecheX86.Text.Version37.fn.ib_class_gen_rule.seg1 33349 :=
  .of_fast binary_wf (by decide +kernel)

theorem code93 : Laid false labels text 33349 ConLecheX86.Text.Version37.fn.ib_class_majors 33606 :=
  .of_fast binary_wf (by decide +kernel)

theorem code94 : Laid false labels text 33606 ConLecheX86.Text.Version37.fn.ib_class_minor_slot 33684 :=
  .of_fast binary_wf (by decide +kernel)

theorem code95 : Laid false labels text 33684 ConLecheX86.Text.Version37.fn.ib_class_minor_ty 34362 :=
  .of_fast binary_wf (by decide +kernel)

theorem code96 : Laid false labels text 34362 ConLecheX86.Text.Version37.fn.ib_class_prefix_binders 34606 :=
  .of_fast binary_wf (by decide +kernel)

theorem code97 : Laid false labels text 34606 ConLecheX86.Text.Version37.fn.ib_class_read 34936 :=
  .of_fast binary_wf (by decide +kernel)

theorem code98 : Laid false labels text 34936 ConLecheX86.Text.Version37.fn.ib_class_read_minor 35465 :=
  .of_fast binary_wf (by decide +kernel)

theorem code99 : Laid false labels text 35465 ConLecheX86.Text.Version37.fn.ib_class_read_slots 36012 :=
  .of_fast binary_wf (by decide +kernel)

theorem code100 : Laid false labels text 36012 ConLecheX86.Text.Version37.fn.ib_class_rec_tys_ok 36513 :=
  .of_fast binary_wf (by decide +kernel)

theorem code101 : Laid false labels text 36513 ConLecheX86.Text.Version37.fn.ib_class_rules_ok 37165 :=
  .of_fast binary_wf (by decide +kernel)

theorem code102 : Laid false labels text 37165 ConLecheX86.Text.Version37.fn.ib_class_seeds 37431 :=
  .of_fast binary_wf (by decide +kernel)

theorem code103 : Laid false labels text 37431 ConLecheX86.Text.Version37.fn.ib_class_stream_recs 37482 :=
  .of_fast binary_wf (by decide +kernel)

theorem code104 : Laid false labels text 37482 ConLecheX86.Text.Version37.fn.ib_classes_ctors 38057 :=
  .of_fast binary_wf (by decide +kernel)

theorem code105 : Laid false labels text 38057 ConLecheX86.Text.Version37.fn.ib_classes_nfs 38204 :=
  .of_fast binary_wf (by decide +kernel)

theorem code106 : Laid false labels text 38204 ConLecheX86.Text.Version37.fn.ib_close_tele 38366 :=
  .of_fast binary_wf (by decide +kernel)

theorem code107 : Laid false labels text 38366 ConLecheX86.Text.Version37.fn.ib_cons_ctors 38563 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
