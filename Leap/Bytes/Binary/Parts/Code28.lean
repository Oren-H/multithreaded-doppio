module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code28

The parts from 413 on, before 424, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code413 : Laid false labels text 127568 ConLecheX86.Text.Version9.fn.struct_eta_expand 127720 :=
  .of_fast binary_wf (by decide +kernel)

theorem code414 : Laid false labels text 127720 ConLecheX86.Text.Version9.fn.struct_eta_full 128323 :=
  .of_fast binary_wf (by decide +kernel)

theorem code415 : Laid false labels text 128323 ConLecheX86.Text.Version9.fn.struct_unit_cert 128519 :=
  .of_fast binary_wf (by decide +kernel)

theorem code416 : Laid false labels text 128519 ConLecheX86.Text.Version9.fn.stuck_irrel 128637 :=
  .of_fast binary_wf (by decide +kernel)

theorem code417 : Laid false labels text 128637 ConLecheX86.Text.Version9.fn.subst_const0 128892 :=
  .of_fast binary_wf (by decide +kernel)

theorem code418 : Laid false labels text 128892 ConLecheX86.Text.Version9.fn.subst_const_all 129516 :=
  .of_fast binary_wf (by decide +kernel)

theorem code419 : Laid false labels text 129516 ConLecheX86.Text.Version9.fn.trust_compiler_ok 129621 :=
  .of_fast binary_wf (by decide +kernel)

theorem code420 : Laid false labels text 129621 ConLecheX86.Text.Version9.fn.unfold_def.seg0 130433 :=
  .of_fast binary_wf (by decide +kernel)

theorem code421 : Laid false labels text 130433 ConLecheX86.Text.Version9.fn.unfold_def.seg1 131085 :=
  .of_fast binary_wf (by decide +kernel)

theorem code422 : Laid false labels text 131085 ConLecheX86.Text.Version9.fn.unit_like_loop 131606 :=
  .of_fast binary_wf (by decide +kernel)

theorem code423 : Laid false labels text 131606 ConLecheX86.Text.Version9.fn.unres_class 132162 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
