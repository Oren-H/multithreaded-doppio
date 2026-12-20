module

public import Leap.Asm
public import Leap.Bytes.Walk
public import Leap.Bytes.LeapAsm.Labels
public import Leap.Bytes.LeapAsm.Text
import all Leap.Asm
import all Leap.AsmPinData

/-!
# The text over the bytes: file 14 of 16 of `ConLecheX86.Text.Version5.code`

Written by `checker/maker/bytes_theorems.lean`; not to be edited (`checker/bytes.sh` compares it with what the
script writes).

Parts of `ConLecheX86.Text.Version5.code` over the section `.hand.text` of the binary `leap-asm`: 42 parts, the
directives 32422 to 34830 of 37507. Each theorem is checked by Lean's kernel by evaluation.
-/

public section

open Leap.Bytes

theorem Leap.Bytes.LeapAsm.Version5.fn.reduce_nat :
    Holds LeapAsm.labels LeapAsm.text 110864 ConLecheX86.Text.Version5.fn.reduce_nat 111216 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.reduce_pin :
    Holds LeapAsm.labels LeapAsm.text 111216 ConLecheX86.Text.Version5.fn.reduce_pin 111552 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.reduce_proj :
    Holds LeapAsm.labels LeapAsm.text 111552 ConLecheX86.Text.Version5.fn.reduce_proj 112294 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.res_walk :
    Holds LeapAsm.labels LeapAsm.text 112294 ConLecheX86.Text.Version5.fn.res_walk 112676 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.rule_body_at :
    Holds LeapAsm.labels LeapAsm.text 112676 ConLecheX86.Text.Version5.fn.rule_body_at 112858 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.rule_get :
    Holds LeapAsm.labels LeapAsm.text 112858 ConLecheX86.Text.Version5.fn.rule_get 112938 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.rule_put :
    Holds LeapAsm.labels LeapAsm.text 112938 ConLecheX86.Text.Version5.fn.rule_put 113020 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.spine :
    Holds LeapAsm.labels LeapAsm.text 113020 ConLecheX86.Text.Version5.fn.spine 113091 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.st_gen_fix :
    Holds LeapAsm.labels LeapAsm.text 113091 ConLecheX86.Text.Version5.fn.st_gen_fix 113346 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.st_gen_var :
    Holds LeapAsm.labels LeapAsm.text 113346 ConLecheX86.Text.Version5.fn.st_gen_var 113578 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.st_intern_str :
    Holds LeapAsm.labels LeapAsm.text 113578 ConLecheX86.Text.Version5.fn.st_intern_str 113735 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.st_mk_app :
    Holds LeapAsm.labels LeapAsm.text 113735 ConLecheX86.Text.Version5.fn.st_mk_app 114105 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.st_mk_bignat :
    Holds LeapAsm.labels LeapAsm.text 114105 ConLecheX86.Text.Version5.fn.st_mk_bignat 114271 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.st_mk_bvar :
    Holds LeapAsm.labels LeapAsm.text 114271 ConLecheX86.Text.Version5.fn.st_mk_bvar 114395 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.st_mk_const :
    Holds LeapAsm.labels LeapAsm.text 114395 ConLecheX86.Text.Version5.fn.st_mk_const 114447 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.st_mk_fvar :
    Holds LeapAsm.labels LeapAsm.text 114447 ConLecheX86.Text.Version5.fn.st_mk_fvar 114517 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.st_mk_lam :
    Holds LeapAsm.labels LeapAsm.text 114517 ConLecheX86.Text.Version5.fn.st_mk_lam 114768 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.st_mk_let :
    Holds LeapAsm.labels LeapAsm.text 114768 ConLecheX86.Text.Version5.fn.st_mk_let 115159 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.st_mk_limax :
    Holds LeapAsm.labels LeapAsm.text 115159 ConLecheX86.Text.Version5.fn.st_mk_limax 115202 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.st_mk_llist :
    Holds LeapAsm.labels LeapAsm.text 115202 ConLecheX86.Text.Version5.fn.st_mk_llist 115340 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.st_mk_lmax :
    Holds LeapAsm.labels LeapAsm.text 115340 ConLecheX86.Text.Version5.fn.st_mk_lmax 115383 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.st_mk_lparam :
    Holds LeapAsm.labels LeapAsm.text 115383 ConLecheX86.Text.Version5.fn.st_mk_lparam 115407 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.st_mk_lsucc :
    Holds LeapAsm.labels LeapAsm.text 115407 ConLecheX86.Text.Version5.fn.st_mk_lsucc 115442 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.st_mk_lzero :
    Holds LeapAsm.labels LeapAsm.text 115442 ConLecheX86.Text.Version5.fn.st_mk_lzero 115465 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.st_mk_nanon :
    Holds LeapAsm.labels LeapAsm.text 115465 ConLecheX86.Text.Version5.fn.st_mk_nanon 115488 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.st_mk_natlit :
    Holds LeapAsm.labels LeapAsm.text 115488 ConLecheX86.Text.Version5.fn.st_mk_natlit 115528 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.st_mk_nnum :
    Holds LeapAsm.labels LeapAsm.text 115528 ConLecheX86.Text.Version5.fn.st_mk_nnum 115557 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.st_mk_nstr :
    Holds LeapAsm.labels LeapAsm.text 115557 ConLecheX86.Text.Version5.fn.st_mk_nstr 115585 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.st_mk_pi :
    Holds LeapAsm.labels LeapAsm.text 115585 ConLecheX86.Text.Version5.fn.st_mk_pi 115836 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.st_mk_proj :
    Holds LeapAsm.labels LeapAsm.text 115836 ConLecheX86.Text.Version5.fn.st_mk_proj 116163 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.st_mk_sort :
    Holds LeapAsm.labels LeapAsm.text 116163 ConLecheX86.Text.Version5.fn.st_mk_sort 116198 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.st_mk_strlit :
    Holds LeapAsm.labels LeapAsm.text 116198 ConLecheX86.Text.Version5.fn.st_mk_strlit 116238 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.std_axiom_ok :
    Holds LeapAsm.labels LeapAsm.text 116238 ConLecheX86.Text.Version5.fn.std_axiom_ok 116564 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.str_lit_to_ctor :
    Holds LeapAsm.labels LeapAsm.text 116564 ConLecheX86.Text.Version5.fn.str_lit_to_ctor 116917 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.struct_eta_cert :
    Holds LeapAsm.labels LeapAsm.text 116917 ConLecheX86.Text.Version5.fn.struct_eta_cert 117195 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.struct_eta_expand :
    Holds LeapAsm.labels LeapAsm.text 117195 ConLecheX86.Text.Version5.fn.struct_eta_expand 117347 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.struct_eta_full :
    Holds LeapAsm.labels LeapAsm.text 117347 ConLecheX86.Text.Version5.fn.struct_eta_full 117950 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.struct_unit_cert :
    Holds LeapAsm.labels LeapAsm.text 117950 ConLecheX86.Text.Version5.fn.struct_unit_cert 118146 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.stuck_irrel :
    Holds LeapAsm.labels LeapAsm.text 118146 ConLecheX86.Text.Version5.fn.stuck_irrel 118264 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.subst_const0 :
    Holds LeapAsm.labels LeapAsm.text 118264 ConLecheX86.Text.Version5.fn.subst_const0 118445 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.subst_const_all :
    Holds LeapAsm.labels LeapAsm.text 118445 ConLecheX86.Text.Version5.fn.subst_const_all 119069 := by
  decide +kernel

theorem Leap.Bytes.LeapAsm.Version5.fn.trust_compiler_ok :
    Holds LeapAsm.labels LeapAsm.text 119069 ConLecheX86.Text.Version5.fn.trust_compiler_ok 119174 := by
  decide +kernel
