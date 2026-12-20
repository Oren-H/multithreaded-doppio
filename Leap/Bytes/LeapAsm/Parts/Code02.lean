module

public import Leap.Asm
public import Leap.Bytes.Walk
public import Leap.Bytes.LeapAsm.Labels
public import Leap.Bytes.LeapAsm.Text
import all Leap.Asm
import all Leap.AsmPinData

/-!
# The text over the bytes: file 3 of 16 of `ConLecheX86.Text.Version5.code`

Written by `checker/maker/bytes_theorems.lean`; not to be edited (`checker/bytes.sh` compares it with what the
script writes).

Parts of `ConLecheX86.Text.Version5.code` over the section `.hand.text` of the binary `leap-asm`: 35 parts, the
directives 5074 to 7592 of 37507. Each theorem is checked by Lean's kernel by evaluation.
-/

public section

open Leap.Bytes

theorem Leap.Bytes.LeapAsm.Version5.fn.family_never_zero :
    Holds LeapAsm.labels LeapAsm.text 18754 ConLecheX86.Text.Version5.fn.family_never_zero 18970 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.former_sort_loop :
    Holds LeapAsm.labels LeapAsm.text 18970 ConLecheX86.Text.Version5.fn.former_sort_loop 19077 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.fr_main :
    Holds LeapAsm.labels LeapAsm.text 19077 ConLecheX86.Text.Version5.fn.fr_main 19250 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.fr_parse :
    Holds LeapAsm.labels LeapAsm.text 19250 ConLecheX86.Text.Version5.fn.fr_parse 19483 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.fr_reset_ids :
    Holds LeapAsm.labels LeapAsm.text 19483 ConLecheX86.Text.Version5.fn.fr_reset_ids 19553 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.has_loose_bvar :
    Holds LeapAsm.labels LeapAsm.text 19553 ConLecheX86.Text.Version5.fn.has_loose_bvar 20213 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_abs_ctor_sorts :
    Holds LeapAsm.labels LeapAsm.text 20213 ConLecheX86.Text.Version5.fn.ib_abs_ctor_sorts 20373 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_alloc :
    Holds LeapAsm.labels LeapAsm.text 20373 ConLecheX86.Text.Version5.fn.ib_alloc 20418 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_ann_eq :
    Holds LeapAsm.labels LeapAsm.text 20418 ConLecheX86.Text.Version5.fn.ib_ann_eq 20633 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_ann_ident :
    Holds LeapAsm.labels LeapAsm.text 20633 ConLecheX86.Text.Version5.fn.ib_ann_ident 20945 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_aux_rule_fire :
    Holds LeapAsm.labels LeapAsm.text 20945 ConLecheX86.Text.Version5.fn.ib_aux_rule_fire 21170 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_block_flags_check :
    Holds LeapAsm.labels LeapAsm.text 21170 ConLecheX86.Text.Version5.fn.ib_block_flags_check 21501 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_block_nest_ctx :
    Holds LeapAsm.labels LeapAsm.text 21501 ConLecheX86.Text.Version5.fn.ib_block_nest_ctx 21795 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_block_reads :
    Holds LeapAsm.labels LeapAsm.text 21795 ConLecheX86.Text.Version5.fn.ib_block_reads 21967 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_block_tables :
    Holds LeapAsm.labels LeapAsm.text 21967 ConLecheX86.Text.Version5.fn.ib_block_tables 22216 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_caps_at :
    Holds LeapAsm.labels LeapAsm.text 22216 ConLecheX86.Text.Version5.fn.ib_caps_at 22585 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_check_agree :
    Holds LeapAsm.labels LeapAsm.text 22585 ConLecheX86.Text.Version5.fn.ib_check_agree 22764 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_check_block :
    Holds LeapAsm.labels LeapAsm.text 22764 ConLecheX86.Text.Version5.fn.ib_check_block 23124 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_check_block_classes :
    Holds LeapAsm.labels LeapAsm.text 23124 ConLecheX86.Text.Version5.fn.ib_check_block_classes 23622 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_check_block_pass :
    Holds LeapAsm.labels LeapAsm.text 23622 ConLecheX86.Text.Version5.fn.ib_check_block_pass 23821 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_check_block_tail :
    Holds LeapAsm.labels LeapAsm.text 23821 ConLecheX86.Text.Version5.fn.ib_check_block_tail 24035 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_check_bound :
    Holds LeapAsm.labels LeapAsm.text 24035 ConLecheX86.Text.Version5.fn.ib_check_bound 24063 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_check_ctors :
    Holds LeapAsm.labels LeapAsm.text 24063 ConLecheX86.Text.Version5.fn.ib_check_ctors 24190 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_check_idx_sorts :
    Holds LeapAsm.labels LeapAsm.text 24190 ConLecheX86.Text.Version5.fn.ib_check_idx_sorts 24291 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_check_ind_decl :
    Holds LeapAsm.labels LeapAsm.text 24291 ConLecheX86.Text.Version5.fn.ib_check_ind_decl 24450 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_check_inds :
    Holds LeapAsm.labels LeapAsm.text 24450 ConLecheX86.Text.Version5.fn.ib_check_inds 24687 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_check_positivity :
    Holds LeapAsm.labels LeapAsm.text 24687 ConLecheX86.Text.Version5.fn.ib_check_positivity 24887 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_check_struct_doms :
    Holds LeapAsm.labels LeapAsm.text 24887 ConLecheX86.Text.Version5.fn.ib_check_struct_doms 24984 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_check_sum_ctor :
    Holds LeapAsm.labels LeapAsm.text 24984 ConLecheX86.Text.Version5.fn.ib_check_sum_ctor 25487 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_check_tables :
    Holds LeapAsm.labels LeapAsm.text 25487 ConLecheX86.Text.Version5.fn.ib_check_tables 25773 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_check_tele :
    Holds LeapAsm.labels LeapAsm.text 25773 ConLecheX86.Text.Version5.fn.ib_check_tele 25850 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_class_fe_r :
    Holds LeapAsm.labels LeapAsm.text 25850 ConLecheX86.Text.Version5.fn.ib_class_fe_r 26048 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_class_fields_agree :
    Holds LeapAsm.labels LeapAsm.text 26048 ConLecheX86.Text.Version5.fn.ib_class_fields_agree 26417 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_class_fields_of :
    Holds LeapAsm.labels LeapAsm.text 26417 ConLecheX86.Text.Version5.fn.ib_class_fields_of 26725 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ib_class_former_ty :
    Holds LeapAsm.labels LeapAsm.text 26725 ConLecheX86.Text.Version5.fn.ib_class_former_ty 26858 := by
  decide +kernel
