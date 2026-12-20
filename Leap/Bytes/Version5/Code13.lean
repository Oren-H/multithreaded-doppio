module

public import Leap.Asm
public import Leap.Bytes.Walk
public import Leap.Bytes.Labels
public import Leap.Bytes.Binary.Text
import all Leap.Asm
import all Leap.AsmPinData

/-!
# The text over the bytes: file 14 of 16 of `ConLecheX86.Text.Version5.code`

Written by `checker/maker/bytes_theorems.lean`; not to be edited (`checker/bytes.sh` compares it with what the
script writes).

Parts of `ConLecheX86.Text.Version5.code` over the section `.hand.text` of the binary of record: 42 parts, the
directives 32422 to 34830 of 37507. Each theorem is checked by Lean's kernel by evaluation.
-/

public section

open Leap.Bytes

theorem Leap.Bytes.Version5.fn.reduce_nat :
    Holds Binary.labels Binary.text 110864 ConLecheX86.Text.Version5.fn.reduce_nat 111216 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.reduce_pin :
    Holds Binary.labels Binary.text 111216 ConLecheX86.Text.Version5.fn.reduce_pin 111552 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.reduce_proj :
    Holds Binary.labels Binary.text 111552 ConLecheX86.Text.Version5.fn.reduce_proj 112294 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.res_walk :
    Holds Binary.labels Binary.text 112294 ConLecheX86.Text.Version5.fn.res_walk 112676 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.rule_body_at :
    Holds Binary.labels Binary.text 112676 ConLecheX86.Text.Version5.fn.rule_body_at 112858 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.rule_get :
    Holds Binary.labels Binary.text 112858 ConLecheX86.Text.Version5.fn.rule_get 112938 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.rule_put :
    Holds Binary.labels Binary.text 112938 ConLecheX86.Text.Version5.fn.rule_put 113020 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.spine :
    Holds Binary.labels Binary.text 113020 ConLecheX86.Text.Version5.fn.spine 113091 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.st_gen_fix :
    Holds Binary.labels Binary.text 113091 ConLecheX86.Text.Version5.fn.st_gen_fix 113346 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.st_gen_var :
    Holds Binary.labels Binary.text 113346 ConLecheX86.Text.Version5.fn.st_gen_var 113578 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.st_intern_str :
    Holds Binary.labels Binary.text 113578 ConLecheX86.Text.Version5.fn.st_intern_str 113735 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.st_mk_app :
    Holds Binary.labels Binary.text 113735 ConLecheX86.Text.Version5.fn.st_mk_app 114105 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.st_mk_bignat :
    Holds Binary.labels Binary.text 114105 ConLecheX86.Text.Version5.fn.st_mk_bignat 114271 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.st_mk_bvar :
    Holds Binary.labels Binary.text 114271 ConLecheX86.Text.Version5.fn.st_mk_bvar 114395 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.st_mk_const :
    Holds Binary.labels Binary.text 114395 ConLecheX86.Text.Version5.fn.st_mk_const 114447 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.st_mk_fvar :
    Holds Binary.labels Binary.text 114447 ConLecheX86.Text.Version5.fn.st_mk_fvar 114517 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.st_mk_lam :
    Holds Binary.labels Binary.text 114517 ConLecheX86.Text.Version5.fn.st_mk_lam 114768 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.st_mk_let :
    Holds Binary.labels Binary.text 114768 ConLecheX86.Text.Version5.fn.st_mk_let 115159 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.st_mk_limax :
    Holds Binary.labels Binary.text 115159 ConLecheX86.Text.Version5.fn.st_mk_limax 115202 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.st_mk_llist :
    Holds Binary.labels Binary.text 115202 ConLecheX86.Text.Version5.fn.st_mk_llist 115340 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.st_mk_lmax :
    Holds Binary.labels Binary.text 115340 ConLecheX86.Text.Version5.fn.st_mk_lmax 115383 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.st_mk_lparam :
    Holds Binary.labels Binary.text 115383 ConLecheX86.Text.Version5.fn.st_mk_lparam 115407 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.st_mk_lsucc :
    Holds Binary.labels Binary.text 115407 ConLecheX86.Text.Version5.fn.st_mk_lsucc 115442 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.st_mk_lzero :
    Holds Binary.labels Binary.text 115442 ConLecheX86.Text.Version5.fn.st_mk_lzero 115465 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.st_mk_nanon :
    Holds Binary.labels Binary.text 115465 ConLecheX86.Text.Version5.fn.st_mk_nanon 115488 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.st_mk_natlit :
    Holds Binary.labels Binary.text 115488 ConLecheX86.Text.Version5.fn.st_mk_natlit 115528 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.st_mk_nnum :
    Holds Binary.labels Binary.text 115528 ConLecheX86.Text.Version5.fn.st_mk_nnum 115557 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.st_mk_nstr :
    Holds Binary.labels Binary.text 115557 ConLecheX86.Text.Version5.fn.st_mk_nstr 115585 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.st_mk_pi :
    Holds Binary.labels Binary.text 115585 ConLecheX86.Text.Version5.fn.st_mk_pi 115836 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.st_mk_proj :
    Holds Binary.labels Binary.text 115836 ConLecheX86.Text.Version5.fn.st_mk_proj 116163 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.st_mk_sort :
    Holds Binary.labels Binary.text 116163 ConLecheX86.Text.Version5.fn.st_mk_sort 116198 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.st_mk_strlit :
    Holds Binary.labels Binary.text 116198 ConLecheX86.Text.Version5.fn.st_mk_strlit 116238 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.std_axiom_ok :
    Holds Binary.labels Binary.text 116238 ConLecheX86.Text.Version5.fn.std_axiom_ok 116564 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.str_lit_to_ctor :
    Holds Binary.labels Binary.text 116564 ConLecheX86.Text.Version5.fn.str_lit_to_ctor 116917 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.struct_eta_cert :
    Holds Binary.labels Binary.text 116917 ConLecheX86.Text.Version5.fn.struct_eta_cert 117195 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.struct_eta_expand :
    Holds Binary.labels Binary.text 117195 ConLecheX86.Text.Version5.fn.struct_eta_expand 117347 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.struct_eta_full :
    Holds Binary.labels Binary.text 117347 ConLecheX86.Text.Version5.fn.struct_eta_full 117950 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.struct_unit_cert :
    Holds Binary.labels Binary.text 117950 ConLecheX86.Text.Version5.fn.struct_unit_cert 118146 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.stuck_irrel :
    Holds Binary.labels Binary.text 118146 ConLecheX86.Text.Version5.fn.stuck_irrel 118264 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.subst_const0 :
    Holds Binary.labels Binary.text 118264 ConLecheX86.Text.Version5.fn.subst_const0 118445 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.subst_const_all :
    Holds Binary.labels Binary.text 118445 ConLecheX86.Text.Version5.fn.subst_const_all 119069 := by
  decide +kernel

theorem Leap.Bytes.Version5.fn.trust_compiler_ok :
    Holds Binary.labels Binary.text 119069 ConLecheX86.Text.Version5.fn.trust_compiler_ok 119174 := by
  decide +kernel
