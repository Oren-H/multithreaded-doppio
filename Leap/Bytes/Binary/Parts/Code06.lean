module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code06

The parts from 96 on, before 113, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section `text`.
Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code96 : Laid false labels text 31568 ConLecheX86.Text.Version14.fn.ib_class_read_slots 32115 :=
  .of_fast binary_wf (by decide +kernel)

theorem code97 : Laid false labels text 32115 ConLecheX86.Text.Version14.fn.ib_class_rec_tys_ok 32616 :=
  .of_fast binary_wf (by decide +kernel)

theorem code98 : Laid false labels text 32616 ConLecheX86.Text.Version14.fn.ib_class_rules_ok 33268 :=
  .of_fast binary_wf (by decide +kernel)

theorem code99 : Laid false labels text 33268 ConLecheX86.Text.Version14.fn.ib_class_seeds 33534 :=
  .of_fast binary_wf (by decide +kernel)

theorem code100 : Laid false labels text 33534 ConLecheX86.Text.Version14.fn.ib_class_stream_recs 33585 :=
  .of_fast binary_wf (by decide +kernel)

theorem code101 : Laid false labels text 33585 ConLecheX86.Text.Version14.fn.ib_classes_ctors 34160 :=
  .of_fast binary_wf (by decide +kernel)

theorem code102 : Laid false labels text 34160 ConLecheX86.Text.Version14.fn.ib_classes_nfs 34307 :=
  .of_fast binary_wf (by decide +kernel)

theorem code103 : Laid false labels text 34307 ConLecheX86.Text.Version14.fn.ib_close_tele 34469 :=
  .of_fast binary_wf (by decide +kernel)

theorem code104 : Laid false labels text 34469 ConLecheX86.Text.Version14.fn.ib_cons_ctors 34666 :=
  .of_fast binary_wf (by decide +kernel)

theorem code105 : Laid false labels text 34666 ConLecheX86.Text.Version14.fn.ib_cons_recs_bare 34850 :=
  .of_fast binary_wf (by decide +kernel)

theorem code106 : Laid false labels text 34850 ConLecheX86.Text.Version14.fn.ib_crec_make.seg0 35682 :=
  .of_fast binary_wf (by decide +kernel)

theorem code107 : Laid false labels text 35682 ConLecheX86.Text.Version14.fn.ib_crec_make.seg1 35683 :=
  .of_fast binary_wf (by decide +kernel)

theorem code108 : Laid false labels text 35683 ConLecheX86.Text.Version14.fn.ib_ctor_groups 36044 :=
  .of_fast binary_wf (by decide +kernel)

theorem code109 : Laid false labels text 36044 ConLecheX86.Text.Version14.fn.ib_drop_vars 36100 :=
  .of_fast binary_wf (by decide +kernel)

theorem code110 : Laid false labels text 36100 ConLecheX86.Text.Version14.fn.ib_family_key_checks 36379 :=
  .of_fast binary_wf (by decide +kernel)

theorem code111 : Laid false labels text 36379 ConLecheX86.Text.Version14.fn.ib_family_telescope 36469 :=
  .of_fast binary_wf (by decide +kernel)

theorem code112 : Laid false labels text 36469 ConLecheX86.Text.Version14.fn.ib_field_sorts 36666 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
