module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code04

The parts from 62 on, before 83, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section `text`.
Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code62 : Laid false labels text 22125 ConLecheX86.Text.Version14.fn.ib_block_nest_ctx 22419 :=
  .of_fast binary_wf (by decide +kernel)

theorem code63 : Laid false labels text 22419 ConLecheX86.Text.Version14.fn.ib_block_reads 22591 :=
  .of_fast binary_wf (by decide +kernel)

theorem code64 : Laid false labels text 22591 ConLecheX86.Text.Version14.fn.ib_block_tables 22840 :=
  .of_fast binary_wf (by decide +kernel)

theorem code65 : Laid false labels text 22840 ConLecheX86.Text.Version14.fn.ib_caps_at 23209 :=
  .of_fast binary_wf (by decide +kernel)

theorem code66 : Laid false labels text 23209 ConLecheX86.Text.Version14.fn.ib_check_agree 23388 :=
  .of_fast binary_wf (by decide +kernel)

theorem code67 : Laid false labels text 23388 ConLecheX86.Text.Version14.fn.ib_check_block 23748 :=
  .of_fast binary_wf (by decide +kernel)

theorem code68 : Laid false labels text 23748 ConLecheX86.Text.Version14.fn.ib_check_block_classes 24246 :=
  .of_fast binary_wf (by decide +kernel)

theorem code69 : Laid false labels text 24246 ConLecheX86.Text.Version14.fn.ib_check_block_pass 24445 :=
  .of_fast binary_wf (by decide +kernel)

theorem code70 : Laid false labels text 24445 ConLecheX86.Text.Version14.fn.ib_check_block_tail 24659 :=
  .of_fast binary_wf (by decide +kernel)

theorem code71 : Laid false labels text 24659 ConLecheX86.Text.Version14.fn.ib_check_bound 24687 :=
  .of_fast binary_wf (by decide +kernel)

theorem code72 : Laid false labels text 24687 ConLecheX86.Text.Version14.fn.ib_check_ctors 24814 :=
  .of_fast binary_wf (by decide +kernel)

theorem code73 : Laid false labels text 24814 ConLecheX86.Text.Version14.fn.ib_check_idx_sorts 24915 :=
  .of_fast binary_wf (by decide +kernel)

theorem code74 : Laid false labels text 24915 ConLecheX86.Text.Version14.fn.ib_check_ind_decl 25074 :=
  .of_fast binary_wf (by decide +kernel)

theorem code75 : Laid false labels text 25074 ConLecheX86.Text.Version14.fn.ib_check_inds 25311 :=
  .of_fast binary_wf (by decide +kernel)

theorem code76 : Laid false labels text 25311 ConLecheX86.Text.Version14.fn.ib_check_positivity 25511 :=
  .of_fast binary_wf (by decide +kernel)

theorem code77 : Laid false labels text 25511 ConLecheX86.Text.Version14.fn.ib_check_struct_doms 25608 :=
  .of_fast binary_wf (by decide +kernel)

theorem code78 : Laid false labels text 25608 ConLecheX86.Text.Version14.fn.ib_check_sum_ctor 26111 :=
  .of_fast binary_wf (by decide +kernel)

theorem code79 : Laid false labels text 26111 ConLecheX86.Text.Version14.fn.ib_check_tables 26397 :=
  .of_fast binary_wf (by decide +kernel)

theorem code80 : Laid false labels text 26397 ConLecheX86.Text.Version14.fn.ib_check_tele 26474 :=
  .of_fast binary_wf (by decide +kernel)

theorem code81 : Laid false labels text 26474 ConLecheX86.Text.Version14.fn.ib_class_fe_r 26672 :=
  .of_fast binary_wf (by decide +kernel)

theorem code82 : Laid false labels text 26672 ConLecheX86.Text.Version14.fn.ib_class_fields_agree 27041 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
