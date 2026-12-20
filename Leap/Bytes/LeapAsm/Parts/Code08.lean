module

public import Leap.Asm
public import Leap.Bytes.Walk
public import Leap.Bytes.LeapAsm.Labels
public import Leap.Bytes.LeapAsm.Text
import all Leap.Asm
import all Leap.AsmPinData

/-!
# The text over the bytes: file 9 of 16 of `ConLecheX86.Text.Version5.code`

Written by `checker/maker/bytes_theorems.lean`; not to be edited (`checker/bytes.sh` compares it with what the
script writes).

Parts of `ConLecheX86.Text.Version5.code` over the section `.hand.text` of the binary `leap-asm`: 35 parts, the
directives 19961 to 22542 of 37507. Each theorem is checked by Lean's kernel by evaluation.
-/

public section

open Leap.Bytes

theorem Leap.Bytes.LeapAsm.Version5.fn.iota_certs_full :
    Holds LeapAsm.labels LeapAsm.text 67335 ConLecheX86.Text.Version5.fn.iota_certs_full 67546 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.iota_index_ok :
    Holds LeapAsm.labels LeapAsm.text 67546 ConLecheX86.Text.Version5.fn.iota_index_ok 67775 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.iota_rec.seg0 :
    Holds LeapAsm.labels LeapAsm.text 67775 ConLecheX86.Text.Version5.fn.iota_rec.seg0 68757 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.iota_rec.seg1 :
    Holds LeapAsm.labels LeapAsm.text 68757 ConLecheX86.Text.Version5.fn.iota_rec.seg1 69206 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.iota_rec_at :
    Holds LeapAsm.labels LeapAsm.text 69206 ConLecheX86.Text.Version5.fn.iota_rec_at 69411 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.is_prop_type :
    Holds LeapAsm.labels LeapAsm.text 69411 ConLecheX86.Text.Version5.fn.is_prop_type 69487 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.kr_ctty_get :
    Holds LeapAsm.labels LeapAsm.text 69487 ConLecheX86.Text.Version5.fn.kr_ctty_get 69493 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.kr_ctty_put :
    Holds LeapAsm.labels LeapAsm.text 69493 ConLecheX86.Text.Version5.fn.kr_ctty_put 69542 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.kr_ctval_get :
    Holds LeapAsm.labels LeapAsm.text 69542 ConLecheX86.Text.Version5.fn.kr_ctval_get 69548 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.kr_ctval_put :
    Holds LeapAsm.labels LeapAsm.text 69548 ConLecheX86.Text.Version5.fn.kr_ctval_put 69597 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.kr_fresh :
    Holds LeapAsm.labels LeapAsm.text 69597 ConLecheX86.Text.Version5.fn.kr_fresh 69635 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.kr_type_get :
    Holds LeapAsm.labels LeapAsm.text 69635 ConLecheX86.Text.Version5.fn.kr_type_get 69774 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.kr_type_put :
    Holds LeapAsm.labels LeapAsm.text 69774 ConLecheX86.Text.Version5.fn.kr_type_put 69987 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.kr_wcore_get :
    Holds LeapAsm.labels LeapAsm.text 69987 ConLecheX86.Text.Version5.fn.kr_wcore_get 70135 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.kr_wcore_put :
    Holds LeapAsm.labels LeapAsm.text 70135 ConLecheX86.Text.Version5.fn.kr_wcore_put 70348 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.kr_x_get :
    Holds LeapAsm.labels LeapAsm.text 70348 ConLecheX86.Text.Version5.fn.kr_x_get 70533 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.kr_x_put :
    Holds LeapAsm.labels LeapAsm.text 70533 ConLecheX86.Text.Version5.fn.kr_x_put 70867 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.lazy_delta :
    Holds LeapAsm.labels LeapAsm.text 70867 ConLecheX86.Text.Version5.fn.lazy_delta 71189 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.lazy_delta_proj :
    Holds LeapAsm.labels LeapAsm.text 71189 ConLecheX86.Text.Version5.fn.lazy_delta_proj 71364 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.lazy_delta_step :
    Holds LeapAsm.labels LeapAsm.text 71364 ConLecheX86.Text.Version5.fn.lazy_delta_step 72088 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.leaf_guard :
    Holds LeapAsm.labels LeapAsm.text 72088 ConLecheX86.Text.Version5.fn.leaf_guard 72654 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.leqv_get :
    Holds LeapAsm.labels LeapAsm.text 72654 ConLecheX86.Text.Version5.fn.leqv_get 72715 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.leqv_put :
    Holds LeapAsm.labels LeapAsm.text 72715 ConLecheX86.Text.Version5.fn.leqv_put 72778 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.lift_loose :
    Holds LeapAsm.labels LeapAsm.text 72778 ConLecheX86.Text.Version5.fn.lift_loose 73404 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.lit_major_to_ctor :
    Holds LeapAsm.labels LeapAsm.text 73404 ConLecheX86.Text.Version5.fn.lit_major_to_ctor 73676 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.lit_ok :
    Holds LeapAsm.labels LeapAsm.text 73676 ConLecheX86.Text.Version5.fn.lit_ok 73910 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.lit_shape_ok :
    Holds LeapAsm.labels LeapAsm.text 73910 ConLecheX86.Text.Version5.fn.lit_shape_ok 74149 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.lps_eq :
    Holds LeapAsm.labels LeapAsm.text 74149 ConLecheX86.Text.Version5.fn.lps_eq 74184 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.lps_has :
    Holds LeapAsm.labels LeapAsm.text 74184 ConLecheX86.Text.Version5.fn.lps_has 74211 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.lps_nodup :
    Holds LeapAsm.labels LeapAsm.text 74211 ConLecheX86.Text.Version5.fn.lps_nodup 74256 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.lvl_equiv :
    Holds LeapAsm.labels LeapAsm.text 74256 ConLecheX86.Text.Version5.fn.lvl_equiv 74402 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.lvl_equiv_list :
    Holds LeapAsm.labels LeapAsm.text 74402 ConLecheX86.Text.Version5.fn.lvl_equiv_list 74508 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.lvl_leq.seg0 :
    Holds LeapAsm.labels LeapAsm.text 74508 ConLecheX86.Text.Version5.fn.lvl_leq.seg0 75373 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.lvl_leq.seg1 :
    Holds LeapAsm.labels LeapAsm.text 75373 ConLecheX86.Text.Version5.fn.lvl_leq.seg1 75389 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.lvl_simplify :
    Holds LeapAsm.labels LeapAsm.text 75389 ConLecheX86.Text.Version5.fn.lvl_simplify 75723 := by
  decide +kernel
