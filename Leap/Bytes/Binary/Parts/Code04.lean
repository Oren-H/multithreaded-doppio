module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code04

The parts from 54 on, before 70, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section `text`.
Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code54 : Laid false labels text 19547 ConLecheX86.Text.Version9.fn.has_loose_bvar 20207 :=
  .of_fast binary_wf (by decide +kernel)

theorem code55 : Laid false labels text 20207 ConLecheX86.Text.Version9.fn.ib_abs_ctor_sorts 20367 :=
  .of_fast binary_wf (by decide +kernel)

theorem code56 : Laid false labels text 20367 ConLecheX86.Text.Version9.fn.ib_alloc 20412 :=
  .of_fast binary_wf (by decide +kernel)

theorem code57 : Laid false labels text 20412 ConLecheX86.Text.Version9.fn.ib_ann_eq 20627 :=
  .of_fast binary_wf (by decide +kernel)

theorem code58 : Laid false labels text 20627 ConLecheX86.Text.Version9.fn.ib_ann_ident 20939 :=
  .of_fast binary_wf (by decide +kernel)

theorem code59 : Laid false labels text 20939 ConLecheX86.Text.Version9.fn.ib_aux_rule_fire 21164 :=
  .of_fast binary_wf (by decide +kernel)

theorem code60 : Laid false labels text 21164 ConLecheX86.Text.Version9.fn.ib_block_flags_check 21495 :=
  .of_fast binary_wf (by decide +kernel)

theorem code61 : Laid false labels text 21495 ConLecheX86.Text.Version9.fn.ib_block_nest_ctx 21789 :=
  .of_fast binary_wf (by decide +kernel)

theorem code62 : Laid false labels text 21789 ConLecheX86.Text.Version9.fn.ib_block_reads 21961 :=
  .of_fast binary_wf (by decide +kernel)

theorem code63 : Laid false labels text 21961 ConLecheX86.Text.Version9.fn.ib_block_tables 22210 :=
  .of_fast binary_wf (by decide +kernel)

theorem code64 : Laid false labels text 22210 ConLecheX86.Text.Version9.fn.ib_caps_at 22579 :=
  .of_fast binary_wf (by decide +kernel)

theorem code65 : Laid false labels text 22579 ConLecheX86.Text.Version9.fn.ib_check_agree 22758 :=
  .of_fast binary_wf (by decide +kernel)

theorem code66 : Laid false labels text 22758 ConLecheX86.Text.Version9.fn.ib_check_block 23118 :=
  .of_fast binary_wf (by decide +kernel)

theorem code67 : Laid false labels text 23118 ConLecheX86.Text.Version9.fn.ib_check_block_classes 23616 :=
  .of_fast binary_wf (by decide +kernel)

theorem code68 : Laid false labels text 23616 ConLecheX86.Text.Version9.fn.ib_check_block_pass 23815 :=
  .of_fast binary_wf (by decide +kernel)

theorem code69 : Laid false labels text 23815 ConLecheX86.Text.Version9.fn.ib_check_block_tail 24029 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
