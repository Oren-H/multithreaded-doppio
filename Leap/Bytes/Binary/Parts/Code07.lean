module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code07

The parts from 98 on, before 115, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section `text`.
Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code98 : Laid false labels text 32638 ConLecheX86.Text.Version9.fn.ib_class_seeds 32904 :=
  .of_fast binary_wf (by decide +kernel)

theorem code99 : Laid false labels text 32904 ConLecheX86.Text.Version9.fn.ib_class_stream_recs 32955 :=
  .of_fast binary_wf (by decide +kernel)

theorem code100 : Laid false labels text 32955 ConLecheX86.Text.Version9.fn.ib_classes_ctors 33530 :=
  .of_fast binary_wf (by decide +kernel)

theorem code101 : Laid false labels text 33530 ConLecheX86.Text.Version9.fn.ib_classes_nfs 33677 :=
  .of_fast binary_wf (by decide +kernel)

theorem code102 : Laid false labels text 33677 ConLecheX86.Text.Version9.fn.ib_close_tele 33839 :=
  .of_fast binary_wf (by decide +kernel)

theorem code103 : Laid false labels text 33839 ConLecheX86.Text.Version9.fn.ib_cons_ctors 34036 :=
  .of_fast binary_wf (by decide +kernel)

theorem code104 : Laid false labels text 34036 ConLecheX86.Text.Version9.fn.ib_cons_recs_bare 34220 :=
  .of_fast binary_wf (by decide +kernel)

theorem code105 : Laid false labels text 34220 ConLecheX86.Text.Version9.fn.ib_crec_make.seg0 35052 :=
  .of_fast binary_wf (by decide +kernel)

theorem code106 : Laid false labels text 35052 ConLecheX86.Text.Version9.fn.ib_crec_make.seg1 35053 :=
  .of_fast binary_wf (by decide +kernel)

theorem code107 : Laid false labels text 35053 ConLecheX86.Text.Version9.fn.ib_ctor_groups 35414 :=
  .of_fast binary_wf (by decide +kernel)

theorem code108 : Laid false labels text 35414 ConLecheX86.Text.Version9.fn.ib_drop_vars 35470 :=
  .of_fast binary_wf (by decide +kernel)

theorem code109 : Laid false labels text 35470 ConLecheX86.Text.Version9.fn.ib_family_key_checks 35749 :=
  .of_fast binary_wf (by decide +kernel)

theorem code110 : Laid false labels text 35749 ConLecheX86.Text.Version9.fn.ib_family_telescope 35839 :=
  .of_fast binary_wf (by decide +kernel)

theorem code111 : Laid false labels text 35839 ConLecheX86.Text.Version9.fn.ib_field_sorts 36036 :=
  .of_fast binary_wf (by decide +kernel)

theorem code112 : Laid false labels text 36036 ConLecheX86.Text.Version9.fn.ib_flags_at 36251 :=
  .of_fast binary_wf (by decide +kernel)

theorem code113 : Laid false labels text 36251 ConLecheX86.Text.Version9.fn.ib_former_shape 36304 :=
  .of_fast binary_wf (by decide +kernel)

theorem code114 : Laid false labels text 36304 ConLecheX86.Text.Version9.fn.ib_fvar_range 36710 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
