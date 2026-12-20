module

public import Leap.Asm
public import Leap.Bytes.Walk
public import Leap.Bytes.LeapAsm.Labels
public import Leap.Bytes.LeapAsm.Text
import all Leap.Asm
import all Leap.AsmPinData

/-!
# The text over the bytes: file 1 of 16 of `ConLecheX86.Text.Version5.code`

Written by `checker/maker/bytes_theorems.lean`; not to be edited (`checker/bytes.sh` compares it with what the
script writes).

Parts of `ConLecheX86.Text.Version5.code` over the section `.hand.text` of the binary `leap-asm`: 21 parts, the
directives 0 to 2477 of 37507. Each theorem is checked by Lean's kernel by evaluation.
-/

public section

open Leap.Bytes

theorem Leap.Bytes.LeapAsm.Version5.fn.cl_check :
    Holds LeapAsm.labels LeapAsm.text 0 ConLecheX86.Text.Version5.fn.cl_check 583 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.abs_range.seg0 :
    Holds LeapAsm.labels LeapAsm.text 583 ConLecheX86.Text.Version5.fn.abs_range.seg0 1415 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.abs_range.seg1 :
    Holds LeapAsm.labels LeapAsm.text 1415 ConLecheX86.Text.Version5.fn.abs_range.seg1 1443 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.all_lparams_defined :
    Holds LeapAsm.labels LeapAsm.text 1443 ConLecheX86.Text.Version5.fn.all_lparams_defined 2057 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.b3_and_pin_ok.seg0 :
    Holds LeapAsm.labels LeapAsm.text 2057 ConLecheX86.Text.Version5.fn.b3_and_pin_ok.seg0 2948 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.b3_and_pin_ok.seg1 :
    Holds LeapAsm.labels LeapAsm.text 2948 ConLecheX86.Text.Version5.fn.b3_and_pin_ok.seg1 3332 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.basis_names_ok :
    Holds LeapAsm.labels LeapAsm.text 3332 ConLecheX86.Text.Version5.fn.basis_names_ok 3998 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.bi_init :
    Holds LeapAsm.labels LeapAsm.text 3998 ConLecheX86.Text.Version5.fn.bi_init 4898 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.check_constant_val :
    Holds LeapAsm.labels LeapAsm.text 4898 ConLecheX86.Text.Version5.fn.check_constant_val 5174 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.cl_decline :
    Holds LeapAsm.labels LeapAsm.text 5174 ConLecheX86.Text.Version5.fn.cl_decline 5207 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.cl_exhausted :
    Holds LeapAsm.labels LeapAsm.text 5207 ConLecheX86.Text.Version5.fn.cl_exhausted 5240 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.cl_reject :
    Holds LeapAsm.labels LeapAsm.text 5240 ConLecheX86.Text.Version5.fn.cl_reject 5273 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.const_ty_at :
    Holds LeapAsm.labels LeapAsm.text 5273 ConLecheX86.Text.Version5.fn.const_ty_at 5370 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.const_val_at :
    Holds LeapAsm.labels LeapAsm.text 5370 ConLecheX86.Text.Version5.fn.const_val_at 5480 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.consts_resolve :
    Holds LeapAsm.labels LeapAsm.text 5480 ConLecheX86.Text.Version5.fn.consts_resolve 6162 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.decl_arms.seg0 :
    Holds LeapAsm.labels LeapAsm.text 6162 ConLecheX86.Text.Version5.fn.decl_arms.seg0 6969 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.decl_arms.seg1 :
    Holds LeapAsm.labels LeapAsm.text 6969 ConLecheX86.Text.Version5.fn.decl_arms.seg1 7132 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.decl_kind :
    Holds LeapAsm.labels LeapAsm.text 7132 ConLecheX86.Text.Version5.fn.decl_kind 7207 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.decl_step :
    Holds LeapAsm.labels LeapAsm.text 7207 ConLecheX86.Text.Version5.fn.decl_step 7282 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.defeq.seg0 :
    Holds LeapAsm.labels LeapAsm.text 7282 ConLecheX86.Text.Version5.fn.defeq.seg0 8042 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.defeq.seg1 :
    Holds LeapAsm.labels LeapAsm.text 8042 ConLecheX86.Text.Version5.fn.defeq.seg1 8252 := by
  decide +kernel
