module

public import Leap.Asm
public import Leap.Bytes.Walk
public import Leap.Bytes.LeapAsm.Labels
public import Leap.Bytes.LeapAsm.Text
import all Leap.Asm
import all Leap.AsmPinData

/-!
# The text over the bytes: file 10 of 16 of `ConLecheX86.Text.Version5.code`

Written by `checker/maker/bytes_theorems.lean`; not to be edited (`checker/bytes.sh` compares it with what the
script writes).

Parts of `ConLecheX86.Text.Version5.code` over the section `.hand.text` of the binary `leap-asm`: 36 parts, the
directives 22542 to 24985 of 37507. Each theorem is checked by Lean's kernel by evaluation.
-/

public section

open Leap.Bytes

theorem Leap.Bytes.LeapAsm.Version5.fn.lvl_subst :
    Holds LeapAsm.labels LeapAsm.text 75723 ConLecheX86.Text.Version5.fn.lvl_subst 76016 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.lvl_zero_where_zero :
    Holds LeapAsm.labels LeapAsm.text 76016 ConLecheX86.Text.Version5.fn.lvl_zero_where_zero 76268 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.lvl_zeroness :
    Holds LeapAsm.labels LeapAsm.text 76268 ConLecheX86.Text.Version5.fn.lvl_zeroness 76380 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.major_is_proof :
    Holds LeapAsm.labels LeapAsm.text 76380 ConLecheX86.Text.Version5.fn.major_is_proof 76518 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.major_to_ctor.seg0 :
    Holds LeapAsm.labels LeapAsm.text 76518 ConLecheX86.Text.Version5.fn.major_to_ctor.seg0 77437 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.major_to_ctor.seg1 :
    Holds LeapAsm.labels LeapAsm.text 77437 ConLecheX86.Text.Version5.fn.major_to_ctor.seg1 77512 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.mk_app_n :
    Holds LeapAsm.labels LeapAsm.text 77512 ConLecheX86.Text.Version5.fn.mk_app_n 77554 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.nat_and :
    Holds LeapAsm.labels LeapAsm.text 77554 ConLecheX86.Text.Version5.fn.nat_and 77622 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.nat_big :
    Holds LeapAsm.labels LeapAsm.text 77622 ConLecheX86.Text.Version5.fn.nat_big 78467 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.nat_binop :
    Holds LeapAsm.labels LeapAsm.text 78467 ConLecheX86.Text.Version5.fn.nat_binop 79046 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.nat_cmp :
    Holds LeapAsm.labels LeapAsm.text 79046 ConLecheX86.Text.Version5.fn.nat_cmp 79090 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.nat_divmod :
    Holds LeapAsm.labels LeapAsm.text 79090 ConLecheX86.Text.Version5.fn.nat_divmod 79437 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.nat_from_dec :
    Holds LeapAsm.labels LeapAsm.text 79437 ConLecheX86.Text.Version5.fn.nat_from_dec 79674 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.nat_gcd_limbs :
    Holds LeapAsm.labels LeapAsm.text 79674 ConLecheX86.Text.Version5.fn.nat_gcd_limbs 79872 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.nat_make :
    Holds LeapAsm.labels LeapAsm.text 79872 ConLecheX86.Text.Version5.fn.nat_make 79922 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.nat_mul :
    Holds LeapAsm.labels LeapAsm.text 79922 ConLecheX86.Text.Version5.fn.nat_mul 80048 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.nat_mul1add :
    Holds LeapAsm.labels LeapAsm.text 80048 ConLecheX86.Text.Version5.fn.nat_mul1add 80125 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.nat_op_certify :
    Holds LeapAsm.labels LeapAsm.text 80125 ConLecheX86.Text.Version5.fn.nat_op_certify 80281 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.nat_op_guard :
    Holds LeapAsm.labels LeapAsm.text 80281 ConLecheX86.Text.Version5.fn.nat_op_guard 80666 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.nat_or :
    Holds LeapAsm.labels LeapAsm.text 80666 ConLecheX86.Text.Version5.fn.nat_or 80739 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.nat_pow_limbs :
    Holds LeapAsm.labels LeapAsm.text 80739 ConLecheX86.Text.Version5.fn.nat_pow_limbs 80960 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.nat_shape :
    Holds LeapAsm.labels LeapAsm.text 80960 ConLecheX86.Text.Version5.fn.nat_shape 81035 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.nat_shl :
    Holds LeapAsm.labels LeapAsm.text 81035 ConLecheX86.Text.Version5.fn.nat_shl 81232 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.nat_shr :
    Holds LeapAsm.labels LeapAsm.text 81232 ConLecheX86.Text.Version5.fn.nat_shr 81403 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.nat_sub :
    Holds LeapAsm.labels LeapAsm.text 81403 ConLecheX86.Text.Version5.fn.nat_sub 81496 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.nat_succ :
    Holds LeapAsm.labels LeapAsm.text 81496 ConLecheX86.Text.Version5.fn.nat_succ 81724 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.nat_view :
    Holds LeapAsm.labels LeapAsm.text 81724 ConLecheX86.Text.Version5.fn.nat_view 81769 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.nat_xor :
    Holds LeapAsm.labels LeapAsm.text 81769 ConLecheX86.Text.Version5.fn.nat_xor 81860 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.of_reduce_ax_ok :
    Holds LeapAsm.labels LeapAsm.text 81860 ConLecheX86.Text.Version5.fn.of_reduce_ax_ok 82069 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ovl_pop_to :
    Holds LeapAsm.labels LeapAsm.text 82069 ConLecheX86.Text.Version5.fn.ovl_pop_to 82167 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.ovl_push :
    Holds LeapAsm.labels LeapAsm.text 82167 ConLecheX86.Text.Version5.fn.ovl_push 82381 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.pa_app :
    Holds LeapAsm.labels LeapAsm.text 82381 ConLecheX86.Text.Version5.fn.pa_app 82483 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.pa_bvar :
    Holds LeapAsm.labels LeapAsm.text 82483 ConLecheX86.Text.Version5.fn.pa_bvar 82557 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.pa_const :
    Holds LeapAsm.labels LeapAsm.text 82557 ConLecheX86.Text.Version5.fn.pa_const 82726 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.pa_decl :
    Holds LeapAsm.labels LeapAsm.text 82726 ConLecheX86.Text.Version5.fn.pa_decl 83218 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.pa_ind :
    Holds LeapAsm.labels LeapAsm.text 83218 ConLecheX86.Text.Version5.fn.pa_ind 83245 := by
  decide +kernel
