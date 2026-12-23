module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version14

/-!
# A text over the bytes of its section: Code27

The parts from 424 on, before 439, of the 483 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code424 : Laid false labels text 142797 ConLecheX86.Text.Version14.fn.st_mk_sort 142827 :=
  .of_fast binary_wf (by decide +kernel)

theorem code425 : Laid false labels text 142827 ConLecheX86.Text.Version14.fn.st_mk_strlit 142867 :=
  .of_fast binary_wf (by decide +kernel)

theorem code426 : Laid false labels text 142867 ConLecheX86.Text.Version14.fn.std_axiom_ok 143193 :=
  .of_fast binary_wf (by decide +kernel)

theorem code427 : Laid false labels text 143193 ConLecheX86.Text.Version14.fn.str_lit_to_ctor 143546 :=
  .of_fast binary_wf (by decide +kernel)

theorem code428 : Laid false labels text 143546 ConLecheX86.Text.Version14.fn.str_of_list 143745 :=
  .of_fast binary_wf (by decide +kernel)

theorem code429 : Laid false labels text 143745 ConLecheX86.Text.Version14.fn.struct_eta_cert 144023 :=
  .of_fast binary_wf (by decide +kernel)

theorem code430 : Laid false labels text 144023 ConLecheX86.Text.Version14.fn.struct_eta_expand 144175 :=
  .of_fast binary_wf (by decide +kernel)

theorem code431 : Laid false labels text 144175 ConLecheX86.Text.Version14.fn.struct_eta_full 144778 :=
  .of_fast binary_wf (by decide +kernel)

theorem code432 : Laid false labels text 144778 ConLecheX86.Text.Version14.fn.struct_unit_cert 144974 :=
  .of_fast binary_wf (by decide +kernel)

theorem code433 : Laid false labels text 144974 ConLecheX86.Text.Version14.fn.stuck_irrel 145092 :=
  .of_fast binary_wf (by decide +kernel)

theorem code434 : Laid false labels text 145092 ConLecheX86.Text.Version14.fn.subst_const0 145347 :=
  .of_fast binary_wf (by decide +kernel)

theorem code435 : Laid false labels text 145347 ConLecheX86.Text.Version14.fn.subst_const_all 145971 :=
  .of_fast binary_wf (by decide +kernel)

theorem code436 : Laid false labels text 145971 ConLecheX86.Text.Version14.fn.trust_compiler_ok 146076 :=
  .of_fast binary_wf (by decide +kernel)

theorem code437 : Laid false labels text 146076 ConLecheX86.Text.Version14.fn.unfold_def.seg0 146881 :=
  .of_fast binary_wf (by decide +kernel)

theorem code438 : Laid false labels text 146881 ConLecheX86.Text.Version14.fn.unfold_def.seg1 147753 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
