module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code01

The parts from 12 on, before 22, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section `text`.
Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code12 : Laid false labels text 4680 ConLecheX86.Text.Version9.fn.consts_resolve 5323 :=
  .of_fast binary_wf (by decide +kernel)

theorem code13 : Laid false labels text 5323 ConLecheX86.Text.Version9.fn.decl_arms.seg0 6106 :=
  .of_fast binary_wf (by decide +kernel)

theorem code14 : Laid false labels text 6106 ConLecheX86.Text.Version9.fn.decl_arms.seg1 6326 :=
  .of_fast binary_wf (by decide +kernel)

theorem code15 : Laid false labels text 6326 ConLecheX86.Text.Version9.fn.decl_kind 6401 :=
  .of_fast binary_wf (by decide +kernel)

theorem code16 : Laid false labels text 6401 ConLecheX86.Text.Version9.fn.decl_step 6461 :=
  .of_fast binary_wf (by decide +kernel)

theorem code17 : Laid false labels text 6461 ConLecheX86.Text.Version9.fn.defeq.seg0 7324 :=
  .of_fast binary_wf (by decide +kernel)

theorem code18 : Laid false labels text 7324 ConLecheX86.Text.Version9.fn.defeq.seg1 7826 :=
  .of_fast binary_wf (by decide +kernel)

theorem code19 : Laid false labels text 7826 ConLecheX86.Text.Version9.fn.defeq_binders 8336 :=
  .of_fast binary_wf (by decide +kernel)

theorem code20 : Laid false labels text 8336 ConLecheX86.Text.Version9.fn.defeq_list 8445 :=
  .of_fast binary_wf (by decide +kernel)

theorem code21 : Laid false labels text 8445 ConLecheX86.Text.Version9.fn.defeq_offset 8837 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
