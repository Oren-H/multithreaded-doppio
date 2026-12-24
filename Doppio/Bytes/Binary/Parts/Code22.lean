module

public import Doppio.Bytes.Fast
public import Doppio.Bytes.Binary.Data
public import Doppio.Bytes.Binary.Symbols
public import Doppio.Bytes.Binary.Texts
import all ConLecheX86Text.Version37

/-!
# A text over the bytes of its section: Code22

The parts from 444 on, before 463, of the 580 parts of `Doppio.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `bytes_parts.lean`; not to be edited.
-/

public section

namespace Doppio.Bytes.Binary

theorem code444 : Laid false labels text 171145 ConLecheX86.Text.Version37.fn.st_mk_proj 171580 :=
  .of_fast binary_wf (by decide +kernel)

theorem code445 : Laid false labels text 171580 ConLecheX86.Text.Version37.fn.st_mk_sort 171610 :=
  .of_fast binary_wf (by decide +kernel)

theorem code446 : Laid false labels text 171610 ConLecheX86.Text.Version37.fn.st_mk_strlit 171650 :=
  .of_fast binary_wf (by decide +kernel)

theorem code447 : Laid false labels text 171650 ConLecheX86.Text.Version37.fn.std_axiom_ok 171976 :=
  .of_fast binary_wf (by decide +kernel)

theorem code448 : Laid false labels text 171976 ConLecheX86.Text.Version37.fn.str_lit_to_ctor 172329 :=
  .of_fast binary_wf (by decide +kernel)

theorem code449 : Laid false labels text 172329 ConLecheX86.Text.Version37.fn.str_of_list 172528 :=
  .of_fast binary_wf (by decide +kernel)

theorem code450 : Laid false labels text 172528 ConLecheX86.Text.Version37.fn.struct_eta_cert 172806 :=
  .of_fast binary_wf (by decide +kernel)

theorem code451 : Laid false labels text 172806 ConLecheX86.Text.Version37.fn.struct_eta_expand 172960 :=
  .of_fast binary_wf (by decide +kernel)

theorem code452 : Laid false labels text 172960 ConLecheX86.Text.Version37.fn.struct_eta_full 173563 :=
  .of_fast binary_wf (by decide +kernel)

theorem code453 : Laid false labels text 173563 ConLecheX86.Text.Version37.fn.struct_unit_cert 173759 :=
  .of_fast binary_wf (by decide +kernel)

theorem code454 : Laid false labels text 173759 ConLecheX86.Text.Version37.fn.stuck_irrel 174035 :=
  .of_fast binary_wf (by decide +kernel)

theorem code455 : Laid false labels text 174035 ConLecheX86.Text.Version37.fn.subst_const0 174290 :=
  .of_fast binary_wf (by decide +kernel)

theorem code456 : Laid false labels text 174290 ConLecheX86.Text.Version37.fn.subst_const_all 174914 :=
  .of_fast binary_wf (by decide +kernel)

theorem code457 : Laid false labels text 174914 ConLecheX86.Text.Version37.fn.trust_compiler_ok 175019 :=
  .of_fast binary_wf (by decide +kernel)

theorem code458 : Laid false labels text 175019 ConLecheX86.Text.Version37.fn.unfold_def.seg0 175820 :=
  .of_fast binary_wf (by decide +kernel)

theorem code459 : Laid false labels text 175820 ConLecheX86.Text.Version37.fn.unfold_def.seg1 176669 :=
  .of_fast binary_wf (by decide +kernel)

theorem code460 : Laid false labels text 176669 ConLecheX86.Text.Version37.fn.unfold_def.seg2 177183 :=
  .of_fast binary_wf (by decide +kernel)

theorem code461 : Laid false labels text 177183 ConLecheX86.Text.Version37.fn.unit_like_loop 177764 :=
  .of_fast binary_wf (by decide +kernel)

theorem code462 : Laid false labels text 177764 ConLecheX86.Text.Version37.fn.unres_class 178384 :=
  .of_fast binary_wf (by decide +kernel)

end Doppio.Bytes.Binary
