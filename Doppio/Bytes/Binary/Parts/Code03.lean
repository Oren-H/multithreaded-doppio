module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version29

/-!
# A text over the bytes of its section: Code03

The parts from 52 on, before 79, of the 545 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code52 : Laid false labels text 21682 ConLecheX86.Text.Version29.fn.env_lit_res 22088 :=
  .of_fast binary_wf (by decide +kernel)

theorem code53 : Laid false labels text 22088 ConLecheX86.Text.Version29.fn.eta_cert 22352 :=
  .of_fast binary_wf (by decide +kernel)

theorem code54 : Laid false labels text 22352 ConLecheX86.Text.Version29.fn.former_sort_loop 22461 :=
  .of_fast binary_wf (by decide +kernel)

theorem code55 : Laid false labels text 22461 ConLecheX86.Text.Version29.fn.fr_main 22634 :=
  .of_fast binary_wf (by decide +kernel)

theorem code56 : Laid false labels text 22634 ConLecheX86.Text.Version29.fn.fr_parse 22989 :=
  .of_fast binary_wf (by decide +kernel)

theorem code57 : Laid false labels text 22989 ConLecheX86.Text.Version29.fn.fr_reset_ids 23180 :=
  .of_fast binary_wf (by decide +kernel)

theorem code58 : Laid false labels text 23180 ConLecheX86.Text.Version29.fn.has_loose_bvar 23840 :=
  .of_fast binary_wf (by decide +kernel)

theorem code59 : Laid false labels text 23840 ConLecheX86.Text.Version29.fn.ib_abs_ctor_sorts 24000 :=
  .of_fast binary_wf (by decide +kernel)

theorem code60 : Laid false labels text 24000 ConLecheX86.Text.Version29.fn.ib_alloc 24045 :=
  .of_fast binary_wf (by decide +kernel)

theorem code61 : Laid false labels text 24045 ConLecheX86.Text.Version29.fn.ib_ann_eq 24260 :=
  .of_fast binary_wf (by decide +kernel)

theorem code62 : Laid false labels text 24260 ConLecheX86.Text.Version29.fn.ib_ann_ident 24572 :=
  .of_fast binary_wf (by decide +kernel)

theorem code63 : Laid false labels text 24572 ConLecheX86.Text.Version29.fn.ib_aux_rule_fire 24797 :=
  .of_fast binary_wf (by decide +kernel)

theorem code64 : Laid false labels text 24797 ConLecheX86.Text.Version29.fn.ib_block_flags_check 25128 :=
  .of_fast binary_wf (by decide +kernel)

theorem code65 : Laid false labels text 25128 ConLecheX86.Text.Version29.fn.ib_block_nest_ctx 25422 :=
  .of_fast binary_wf (by decide +kernel)

theorem code66 : Laid false labels text 25422 ConLecheX86.Text.Version29.fn.ib_block_reads 25594 :=
  .of_fast binary_wf (by decide +kernel)

theorem code67 : Laid false labels text 25594 ConLecheX86.Text.Version29.fn.ib_block_tables 25843 :=
  .of_fast binary_wf (by decide +kernel)

theorem code68 : Laid false labels text 25843 ConLecheX86.Text.Version29.fn.ib_caps_at 26212 :=
  .of_fast binary_wf (by decide +kernel)

theorem code69 : Laid false labels text 26212 ConLecheX86.Text.Version29.fn.ib_check_agree 26391 :=
  .of_fast binary_wf (by decide +kernel)

theorem code70 : Laid false labels text 26391 ConLecheX86.Text.Version29.fn.ib_check_block 26751 :=
  .of_fast binary_wf (by decide +kernel)

theorem code71 : Laid false labels text 26751 ConLecheX86.Text.Version29.fn.ib_check_block_classes 27249 :=
  .of_fast binary_wf (by decide +kernel)

theorem code72 : Laid false labels text 27249 ConLecheX86.Text.Version29.fn.ib_check_block_pass 27448 :=
  .of_fast binary_wf (by decide +kernel)

theorem code73 : Laid false labels text 27448 ConLecheX86.Text.Version29.fn.ib_check_block_tail 27662 :=
  .of_fast binary_wf (by decide +kernel)

theorem code74 : Laid false labels text 27662 ConLecheX86.Text.Version29.fn.ib_check_bound 27690 :=
  .of_fast binary_wf (by decide +kernel)

theorem code75 : Laid false labels text 27690 ConLecheX86.Text.Version29.fn.ib_check_ctors 27817 :=
  .of_fast binary_wf (by decide +kernel)

theorem code76 : Laid false labels text 27817 ConLecheX86.Text.Version29.fn.ib_check_idx_sorts 27918 :=
  .of_fast binary_wf (by decide +kernel)

theorem code77 : Laid false labels text 27918 ConLecheX86.Text.Version29.fn.ib_check_ind_decl 28077 :=
  .of_fast binary_wf (by decide +kernel)

theorem code78 : Laid false labels text 28077 ConLecheX86.Text.Version29.fn.ib_check_inds 28314 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
