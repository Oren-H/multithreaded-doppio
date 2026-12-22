module

public import Leap.Bytes.Fast
public import Leap.Bytes.Binary.Data
public import Leap.Bytes.Binary.Symbols
public import Leap.Bytes.Binary.Texts
import all ConLecheX86Text.Version9

/-!
# A text over the bytes of its section: Code24

The parts from 345 on, before 353, of the 458 parts of `Leap.Bytes.Binary.checkerCode`, laid over the section
`text`. Lean's kernel checks each theorem by evaluation.

Written by `checker/maker/bytes_parts.lean`; not to be edited.
-/

public section

namespace Leap.Bytes.Binary

theorem code345 : Laid false labels text 108516 ConLecheX86.Text.Version9.fn.prepare_major 108719 :=
  .of_fast binary_wf (by decide +kernel)

theorem code346 : Laid false labels text 108719 ConLecheX86.Text.Version9.fn.proof_irrel 108908 :=
  .of_fast binary_wf (by decide +kernel)

theorem code347 : Laid false labels text 108908 ConLecheX86.Text.Version9.fn.prop_irrel 109005 :=
  .of_fast binary_wf (by decide +kernel)

theorem code348 : Laid false labels text 109005 ConLecheX86.Text.Version9.fn.prop_pw.seg0 109774 :=
  .of_fast binary_wf (by decide +kernel)

theorem code349 : Laid false labels text 109774 ConLecheX86.Text.Version9.fn.prop_pw.seg1 110210 :=
  .of_fast binary_wf (by decide +kernel)

theorem code350 : Laid false labels text 110210 ConLecheX86.Text.Version9.fn.ps_lines.seg0 111303 :=
  .of_fast binary_wf (by decide +kernel)

theorem code351 : Laid false labels text 111303 ConLecheX86.Text.Version9.fn.ps_lines.seg1 112507 :=
  .of_fast binary_wf (by decide +kernel)

theorem code352 : Laid false labels text 112507 ConLecheX86.Text.Version9.fn.ps_lines.seg2 113636 :=
  .of_fast binary_wf (by decide +kernel)

end Leap.Bytes.Binary
