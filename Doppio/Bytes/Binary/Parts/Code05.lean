module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version26

/-!
# A text over the bytes of its section: Code05

The parts from 98 on, before 119, of the 537 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code98 : Laid false labels text 34054 ConLecheX86.Text.Version26.fn.ib_class_read_minor 34583 :=
  .of_fast binary_wf (by decide +kernel)

theorem code99 : Laid false labels text 34583 ConLecheX86.Text.Version26.fn.ib_class_read_slots 35130 :=
  .of_fast binary_wf (by decide +kernel)

theorem code100 : Laid false labels text 35130 ConLecheX86.Text.Version26.fn.ib_class_rec_tys_ok 35631 :=
  .of_fast binary_wf (by decide +kernel)

theorem code101 : Laid false labels text 35631 ConLecheX86.Text.Version26.fn.ib_class_rules_ok 36283 :=
  .of_fast binary_wf (by decide +kernel)

theorem code102 : Laid false labels text 36283 ConLecheX86.Text.Version26.fn.ib_class_seeds 36549 :=
  .of_fast binary_wf (by decide +kernel)

theorem code103 : Laid false labels text 36549 ConLecheX86.Text.Version26.fn.ib_class_stream_recs 36600 :=
  .of_fast binary_wf (by decide +kernel)

theorem code104 : Laid false labels text 36600 ConLecheX86.Text.Version26.fn.ib_classes_ctors 37175 :=
  .of_fast binary_wf (by decide +kernel)

theorem code105 : Laid false labels text 37175 ConLecheX86.Text.Version26.fn.ib_classes_nfs 37322 :=
  .of_fast binary_wf (by decide +kernel)

theorem code106 : Laid false labels text 37322 ConLecheX86.Text.Version26.fn.ib_close_tele 37484 :=
  .of_fast binary_wf (by decide +kernel)

theorem code107 : Laid false labels text 37484 ConLecheX86.Text.Version26.fn.ib_cons_ctors 37681 :=
  .of_fast binary_wf (by decide +kernel)

theorem code108 : Laid false labels text 37681 ConLecheX86.Text.Version26.fn.ib_cons_recs_bare 37865 :=
  .of_fast binary_wf (by decide +kernel)

theorem code109 : Laid false labels text 37865 ConLecheX86.Text.Version26.fn.ib_crec_make.seg0 38697 :=
  .of_fast binary_wf (by decide +kernel)

theorem code110 : Laid false labels text 38697 ConLecheX86.Text.Version26.fn.ib_crec_make.seg1 38698 :=
  .of_fast binary_wf (by decide +kernel)

theorem code111 : Laid false labels text 38698 ConLecheX86.Text.Version26.fn.ib_ctor_groups 39059 :=
  .of_fast binary_wf (by decide +kernel)

theorem code112 : Laid false labels text 39059 ConLecheX86.Text.Version26.fn.ib_drop_vars 39115 :=
  .of_fast binary_wf (by decide +kernel)

theorem code113 : Laid false labels text 39115 ConLecheX86.Text.Version26.fn.ib_family_key_checks 39394 :=
  .of_fast binary_wf (by decide +kernel)

theorem code114 : Laid false labels text 39394 ConLecheX86.Text.Version26.fn.ib_family_telescope 39484 :=
  .of_fast binary_wf (by decide +kernel)

theorem code115 : Laid false labels text 39484 ConLecheX86.Text.Version26.fn.ib_field_sorts 39681 :=
  .of_fast binary_wf (by decide +kernel)

theorem code116 : Laid false labels text 39681 ConLecheX86.Text.Version26.fn.ib_flags_at 39896 :=
  .of_fast binary_wf (by decide +kernel)

theorem code117 : Laid false labels text 39896 ConLecheX86.Text.Version26.fn.ib_former_shape 39949 :=
  .of_fast binary_wf (by decide +kernel)

theorem code118 : Laid false labels text 39949 ConLecheX86.Text.Version26.fn.ib_fvar_range 40355 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
